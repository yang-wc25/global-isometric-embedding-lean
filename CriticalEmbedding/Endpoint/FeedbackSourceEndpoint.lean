import CriticalEmbedding.Endpoint.WaveformSourceEndpoint
import CriticalEmbedding.Convergence.PhysicalCorrectionOrderBudget

/-!
# Finite feedback orders on the actual installed endpoint

The number of extra carrier returns is fixed before the corresponding
atlas observations and initial amplitude. The order of the first array
and demand is the next output grade plus three plus that number; the
position requires one more derivative. All these rows belong to the
same comparison pair. Discarding derivatives keeps its original price.

The endpoint retains its initial allowance and its installed map. Only
positive-index caps are intersected after installation. The source at
index zero is paid by the amplitude bound of the actual reached state.
Finite component solves are still required: the source estimates alone
do not produce the mean solution or the subsequent feedback sources.
-/

noncomputable section

open Set Filter Manifold Bundle Topology GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff BigOperators NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1
open Installation.TerminalMetricBudget TerminalMetricBudget.InstalledPacket

universe u v

variable {n a : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {«ι» : Type v} [Fintype «ι»]

local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "Scale" => {r : ℝ // 0 < r}
local notation "State" => PhysicalIterationState (n := n) (M := M)
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M
local notation "MetricData" => Reference.Draft.Metric n M

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local instance (priority := 2100) feedbackSourceFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

@[reducible] private local instance (priority := 2500) feedbackSourceRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

/-- The already priced first block is retained when the later feedback
orders and four-weight fees are installed on the transfer family. -/
theorem exists_feedback_physical_blocks_with_first (A : BufferedScalarAtlas «ι» n M)
    (returns : ℕ → ℕ) (first : TransferBlock) (comparison velocity : ℕ → ℝ≥0)
    (firstGrade : first.grade = Convergence.Checks.outputGrade (blockExponent 0))
    (firstExponent : first.ε = blockExponent 0/2048)
    (firstComparison : first.comparisonPrice = comparison 0)
    (firstVelocity : first.velocityPrice = velocity 0)
    (firstObservation : CorrectionSourceObservation A first (physicalFeedbackOrder 0 (returns 0))) :
    ∃ B : PhysicalTransferBlocks A, B.block 0 = first ∧ QuarticBlockPrices B comparison velocity ∧
      ∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3+returns r) := by
  obtain ⟨blocks,same,shape,_,observed⟩ := exists_correctionFeedback_blockFamily_with_first A
    returns first comparison velocity firstGrade firstExponent firstComparison firstVelocity firstObservation
  have increasing (r : ℕ) : (blocks r).grade ≤ (blocks (r+1)).grade := by
    rw [(shape r).1,(shape (r+1)).1]
    exact physicalOutputGrade_mono r
  have lower (r : ℕ) : CorrectionSourceObservation A (blocks r) ((blocks (r+1)).grade+3) := by
    intro c s hs i z hz
    exact (observed r c s hs i z hz).lower_grade (by omega)
  exact ⟨PhysicalTransferBlocks.of_correction_source A blocks increasing lower,same,shape,observed⟩

/-- Elect the atlas prices for every finite feedback order before the
first installation. The moment order remains the original output grade. -/
theorem exists_feedback_quartic_blocks (A : BufferedScalarAtlas «ι» n M) (returns : ℕ → ℕ)
    (K fee : ℕ → Fin 4 → ℝ≥0) :
    ∃ B : PhysicalTransferBlocks A,
      QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
        (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
        (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      ∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3+returns r) := by
  let comparison := fun r ↦ quarticBlockComparisonPrice
    (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)
  let velocity := fun r ↦ quarticBlockVelocityPrice (K r)
  obtain ⟨first,grade,exponent,comp,vel,obs⟩ := exists_correctionFeedback_first_block
    A (returns 0) (comparison 0) (velocity 0)
  obtain ⟨B,_,shape,observed⟩ := exists_feedback_physical_blocks_with_first A returns first
    comparison velocity grade exponent comp vel obs
  exact ⟨B,shape,observed⟩

/-- Source rows at the selected finite order, on the actual state and
with the original first amplitude kept separately from its allowance. -/
def EndpointCorrectionOrderReader (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (orders : ℕ → ℕ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1) (g : MetricData)
    (Fstar : M → V) (μ L α h : ℝ) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) : Prop :=
  ∀ r (p : State), PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ) r p →
    p.amplitude ≤ h → p.amplitude ≤ finiteExitCap A B analytic ρ hρ r → ‖p.low A c s‖ ≤ ρ →
    PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ r (orders r) p

section Tail

variable [CompactSpace M] [T2Space M]

/-- Refining future source and reference caps does not alter the first
amplitude or the finite physical installation which attained it. -/
theorem exists_joint_endpoint_order_tail (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (orders : ℕ → ℕ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1) (g : MetricData)
    (Fstar : M → V) (smooth : ContMDiff IM IV ∞ Fstar) (μ L α : ℝ)
    (initial sourceCap : ℕ → ℝ) (initialPos : ∀ r, 0 < initial r) (sourcePos : ∀ r, 0 < sourceCap r)
    (ρ : ℝ) (hρ : 0 < ρ)
    (atZero : physicalUniformThreshold A B.block sourceCap ρ hρ 0 = installedQuarticAmplitude A B initial ρ hρ)
    (source : PhysicalCorrectionOrderClass A c s hs B.block orders g Fstar μ L α sourceCap ρ hρ) :
    ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧ analytic 0 = initial 0 ∧
      installedQuarticAmplitude A B analytic ρ hρ = installedQuarticAmplitude A B initial ρ hρ ∧
      EndpointReferenceTable A B c s Fstar analytic ρ hρ ∧
      EndpointCorrectionOrderReader A B orders c s hs g Fstar μ L α
        (installedQuarticAmplitude A B initial ρ hρ) analytic ρ hρ := by
  obtain ⟨refCap,refPos,refZero,refSmall,_,refTable⟩ :=
    exists_refined_endpoint_reference_tail A B c s Fstar smooth initial initialPos ρ hρ
  let analytic := fun r : ℕ ↦ if r = 0 then refCap r else min (refCap r) (sourceCap r)
  have same : analytic 0 = initial 0 := by simpa only [analytic,if_pos rfl] using refZero
  have toRef (r : ℕ) : analytic r ≤ refCap r := by
    by_cases hr : r = 0 <;> simp [analytic,hr]
  refine ⟨analytic,?_,same,installedQuarticAmplitude_initial_congr A B analytic initial ρ hρ same,?_,?_⟩
  · intro r
    refine ⟨?_,(toRef r).trans (refSmall r)⟩
    by_cases hr : r = 0
    · simpa only [analytic,hr,if_pos rfl] using refPos 0
    · simpa only [analytic,if_neg hr] using lt_min (refPos r) (sourcePos r)
  · intro r h u hh paid hu hu1 i j hj grade z hz
    exact refTable r h u hh (paid.trans (finiteExitCap_mono A B analytic refCap ρ hρ toRef (r+1)))
      hu hu1 i j hj grade z hz
  · intro r p standard seed entry low
    apply source r p standard _ low
    by_cases hr : r = 0
    · subst r
      rw [atZero]
      exact seed
    · have toSource : analytic r ≤ sourceCap r := by
        simpa only [analytic,if_neg hr] using min_le_right (refCap r) (sourceCap r)
      exact entry.trans ((finiteExitCap_le_uniform A B analytic ρ hρ r).trans
        (min_le_min toSource le_rfl))

/-- A finite order quote reads the true raw graph and every performed
increment through the prepaid first order. Stage slopes are unchanged. -/
def FeedbackFiniteSourceQuote (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (orders : ℕ → ℕ) (g : MetricData) (L α firstCap ρ : ℝ) (hρ : 0 < ρ) : Prop :=
  ∀ (initial : ℕ → ℝ) (positive : ∀ r, 0 < initial r), initial 0 ≤ firstCap →
  ∀ (F P : ℕ → M → V) (m : ℕ) (slope : ℕ → ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1) (μ : ℝ),
    0 < μ → μ ≤ 1 → ContMDiff IM IV ∞ (F 0) → (∀ i < m, ContMDiff IM IV ∞ (P i)) →
    (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
    let h := installedQuarticAmplitude A B initial ρ hρ
    let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
    let cap := finiteExitCap A B initial ρ hρ
    BlockEntrance (PhysicalIterationStandard A c s hs B.block g (F m) ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 cap ρ 0
      (PhysicalIterationState.first h seed.1 seed.2.1) →
    NativeReferenceSecondThird A c s (1/2) (F m) → NativeSourcePositiveJets A (F 0) μ h (orders 0+1) s →
    (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 2 ≤ k → k ≤ orders 0 →
      (h^(B.block 0).ε)^(k-1)*‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤
        referenceJetStageQuarter m (slope i)) →
    ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧ analytic 0 = initial 0 ∧
      installedQuarticAmplitude A B analytic ρ hρ = h ∧ EndpointReferenceTable A B c s (F m) analytic ρ hρ ∧
      EndpointCorrectionOrderReader A B orders c s hs g (F m) μ L α h analytic ρ hρ

/-- The order table is paid before the initial request and the actual
waveforms. The low geometry price remains the absolute bound one half. -/
theorem exists_feedback_finite_source_quote (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) (g : MetricData) :
    ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius → ∀ (B : PhysicalTransferBlocks A) (orders : ℕ → ℕ),
      (∀ r, (B.block r).grade ≤ (B.block (r+1)).grade) → (∀ r, (B.block (r+1)).grade ≤ orders r) →
      (∀ r, CorrectionSourceObservation A (B.block r) (orders r)) →
      ∃ firstCap : ℝ, 0 < firstCap ∧ FeedbackFiniteSourceQuote A B orders g L α firstCap ρ hρ := by
  obtain ⟨L,α,radius,hL,hα,hrad,h1,book⟩ := exists_prepaid_physicalCorrectionOrderClass A hA g (1/2)
  refine ⟨L,α,radius,hL,hα,hrad,h1,?_⟩
  intro ρ hρ within B orders increasing enough observed
  obtain ⟨firstCap,paidFirst,issue⟩ := book ρ hρ within (B.block 0) (B.block 1).grade (orders 0)
  refine ⟨firstCap,paidFirst,?_⟩
  intro initial positive capped F P m slope c s hs μ hμ hμ1 raw smooth step h seed cap start low rawRows quarters
  have capPos (r : ℕ) : 0 < cap r := (finiteExitCap_spec A B c s hs initial positive ρ hρ r).1
  have first : cap 0 ≤ firstCap :=
    ((finiteExitCap_le_uniform A B initial ρ hρ 0).trans (min_le_left _ _)).trans capped
  have policy := physicalInitialAmplitude_spec A B.block cap ρ hρ capPos
  obtain ⟨sourceCap,sourcePos,_,atZero,_,_,sourceClass⟩ :=
    issue cap capPos first B.block orders rfl rfl rfl increasing enough observed c s hs F P slope m
      step raw smooth low μ hμ hμ1 rawRows quarters
      ⟨start.1,start.2.1,start.2.2.1,policy.2.2,start.2.2.2.2⟩
  exact exists_joint_endpoint_order_tail A B orders c s hs g (F m)
    (installed_maps_smooth F P m s slope raw smooth step m le_rfl)
    μ L α initial sourceCap positive (fun r ↦ (sourcePos r).1) ρ hρ atZero sourceClass

/-- Reserve the original quartic order and a separately requested observer
on one transfer family, before any term of the installed history is selected.
In particular the priced block's output grade is not raised to the observer.
The resulting source quote is used at the original first amplitude. -/
theorem exists_prepaid_quartic_observer_source_quote
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i z, |A.cutoff i z| ≤ 1) (g : MetricData)
    (depth observer : ℕ → ℕ) :
    ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
      ∀ K fee : ℕ → Fin 4 → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B
          (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent (r+1)))
            (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        let low := fun r ↦ (B.block (r+1)).grade+5+3*depth r
        let order := fun r ↦ max (low r) (observer r)
        (∀ r, CorrectionSourceObservation A (B.block r) (order r)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius →
          ∃ firstCap : ℝ, 0 < firstCap ∧ FeedbackFiniteSourceQuote A B order g L α firstCap ρ hρ := by
  obtain ⟨L,α,radius,hL,hα,hRadius,unit,buy⟩ := exists_feedback_finite_source_quote A hA g
  refine ⟨L,α,radius,hL,hα,hRadius,unit,?_⟩
  intro K fee
  let returns (r : ℕ) :=
    max (2+3*depth r) (observer r-(Convergence.Checks.outputGrade (blockExponent (r+1))+3))
  obtain ⟨B,prices,source⟩ := exists_feedback_quartic_blocks A returns K fee
  refine ⟨B,prices,?_⟩
  intro low order
  have order_eq (r : ℕ) : (B.block (r+1)).grade+3+returns r = order r := by
    dsimp only [returns,order,low]
    rw [(prices (r+1)).1]
    omega
  have observed (r : ℕ) : CorrectionSourceObservation A (B.block r) (order r) := by
    rw [← order_eq r]
    exact source r
  refine ⟨observed,?_⟩
  intro ρ hρ within
  apply buy ρ hρ within B order
  · intro r
    rw [(prices r).1,(prices (r+1)).1]
    exact physicalOutputGrade_mono r
  · intro r
    exact (show (B.block (r+1)).grade ≤ low r from by dsimp only [low]; omega).trans
      (le_max_left _ _)
  · exact observed

#print axioms exists_prepaid_quartic_observer_source_quote

end Tail

section Reached

theorem EndpointCorrectionOrderReader.on_reached
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {orders : ℕ → ℕ}
    {c : «ι» → E n} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {Fstar : M → E (criticalDim n)}
    {μ L α ρ h : ℝ} {hp : 0 < h} {hsmall : h < 1} {hρ : 0 < ρ} {analytic β : ℕ → ℝ}
    (reader : EndpointCorrectionOrderReader A B orders c s hs g Fstar μ L α h analytic ρ hρ)
    {record : ℕ → State → State → Prop} {r : ℕ} {p : State}
    (chain : (finiteExitSystem A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ).Reached record (PhysicalIterationState.first h hp hsmall) r p)
    (standard : PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap A B analytic ρ hρ r) (low : ‖p.low A c s‖ ≤ ρ) :
    PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ r (orders r) p :=
  reader r p standard (reached_weight_amplitude_le_initial (A:=A) (B:=B)
    (c:=c) (s:=s) (hs:=hs) (g:=g) (Fstar:=Fstar) (μ:=μ) (ρ:=ρ) (hρ:=hρ)
    (h:=h) (hp:=hp) (hsmall:=hsmall) (analytic:=analytic) (β:=β)
    (record:=record) (r:=r) (p:=p) chain) entry low

/-- The retained source uses exactly the block and state of each recorded
physical edge, rather than a separately elected comparison map. -/
theorem EndpointCorrectionOrderReader.on_run {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {orders : ℕ → ℕ}
    {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {g : MetricData} {Fstar : M → V} {μ ρ h : ℝ} {hp : 0 < h} {hsmall : h < 1}
    {hρ : 0 < ρ} {analytic β : ℕ → ℝ} {L α : ℝ}
    (reader : EndpointCorrectionOrderReader A B orders c s hs g Fstar μ L α h analytic ρ hρ)
    (H : AttainedLocalRun (finiteExitSystem A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ) (finiteExitCap A B analytic ρ hρ) ρ
      (PhysicalIterationState.first h hp hsmall)) (j : ℕ) :
    PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ (stageIndex H.entry j)
      (orders (stageIndex H.entry j)) (H.state j) := by
  have edge : PhysicalFiniteStep A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ (stageIndex H.entry j) (H.state j) (H.state (j+1)) := H.edge j
  have amplitude := amplitude_closed_form (fun k ↦ (H.state k).amplitude)
    (H.state 0).positive H.next j
  rw [H.initial] at amplitude
  change (H.state j).amplitude = h ^ ((65/32 : ℝ)^j) at amplitude
  have small : (H.state j).amplitude ≤ h := by
    rw [amplitude]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hsmall.le
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 65/32) : 1 ≤ (65/32 : ℝ)^j)
  exact reader _ _ edge.input small edge.entry edge.low.le

end Reached

section Series

variable [CompactSpace M] [T2Space M]

/-- The remaining finite solver consumes the measured order table and
reference rows at the actual reached state. Its four weights remain real
outputs of the same finite correction, not assumptions on a future run. -/
def FeedbackSourceComponentSolves (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (orders : ℕ → ℕ) (g : MetricData) (Fstar : M → V) (μ : ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (analytic β : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (L α rowPrice : ℝ) : Prop :=
  let σ := (s : ℝ)*μ
  let cap := finiteExitCap A B analytic ρ hρ
  let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
  ∀ r p, «D».Reached record (PhysicalIterationState.first h hp hsmall) r p → «D».standard r p →
    p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
    PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ r (orders r) p →
    IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
    ∃ selected, PhysicalQuarticComponentSolves A c s hs B.block g Fstar σ r (β r) p (K r) (fee r) selected

/-- The actual packet series retains every incoming source table at its
prepaid feedback order, and all four target clauses concern this map. -/
def FeedbackExecutedSourceSeries (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (orders : ℕ → ℕ) (g : MetricData) (Fstar : M → V) (μ : ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (analytic β : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (L α rowPrice : ℝ) : Prop :=
  let σ := (s : ℝ)*μ
  let cap := finiteExitCap A B analytic ρ hρ
  let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  ∃ (H : AttainedLocalRun «D» cap ρ (PhysicalIterationState.first h hp hsmall))
    (W : ℕ → Fin 4 → QuarticWeight n M),
    (∀ j, let r := stageIndex H.entry j
      PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ r (orders r) (H.state j) ∧
      IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r (H.state j) ∧
      PricedQuarticWeights A c s hs B.block g Fstar σ r (β r) (H.state j) (K r) (fee r) (W j)) ∧
    (∀ j, (H.state j).move (H.state (j+1)) =
      (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (H.state j).amplitude)) ∧
    PrescribedMetricWitness g (fun x ↦ Fstar x + ∑' j, σ •
      (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (H.state j).amplitude) x)

/-- The preparation keeps the attained first amplitude and source, and
returns the actual series when the remaining finite solves are supplied. -/
def FeedbackSourcePreparation (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (orders : ℕ → ℕ) (g : MetricData) (Fstar : M → V) (μ : ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) (L α : ℝ) : Prop :=
  let h := installedQuarticAmplitude A B initial ρ hρ
  let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  ∃ (analytic : ℕ → ℝ) (rowPrice : ℝ), (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
    analytic 0 = initial 0 ∧ installedQuarticAmplitude A B analytic ρ hρ = h ∧ 0 ≤ rowPrice ∧
    EndpointReferenceTable A B c s Fstar analytic ρ hρ ∧
    InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
    EndpointCorrectionOrderReader A B orders c s hs g Fstar μ L α h analytic ρ hρ ∧
    (FeedbackSourceComponentSolves A B orders g Fstar μ c s hs K fee analytic β ρ hρ h seed.1 seed.2.1 L α rowPrice →
      FeedbackExecutedSourceSeries A B orders g Fstar μ c s hs K fee analytic β ρ hρ h seed.1 seed.2.1 L α rowPrice)

/-- The installed source and its continuation from four priced weights on each reached prefix. -/
def FeedbackPricedSourcePreparation (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (orders : ℕ → ℕ) (g : MetricData) (Fstar : M → V) (μ : ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) (L α : ℝ) : Prop :=
  let h := installedQuarticAmplitude A B initial ρ hρ
  let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  ∃ (analytic : ℕ → ℝ) (rowPrice : ℝ), (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
    analytic 0 = initial 0 ∧ installedQuarticAmplitude A B analytic ρ hρ = h ∧ 0 ≤ rowPrice ∧
    EndpointReferenceTable A B c s Fstar analytic ρ hρ ∧
    InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
    EndpointCorrectionOrderReader A B orders c s hs g Fstar μ L α h analytic ρ hρ ∧
    (ReachablePricedQuarticWeights A c s hs B.block g Fstar ((s : ℝ)*μ) K fee β
      (finiteExitCap A B analytic ρ hρ) ρ (PhysicalIterationState.first h seed.1 seed.2.1) →
      FeedbackExecutedSourceSeries A B orders g Fstar μ c s hs K fee analytic β ρ hρ h seed.1 seed.2.1 L α rowPrice)

private theorem feedback_component_supply_of_readers
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {orders : ℕ → ℕ}
    {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s:ℝ)≤1} {g : MetricData} {Fstar : M → V}
    {μ ρ h L α rowPrice : ℝ} {hp : 0<h} {hsmall : h<1} {hρ : 0<ρ}
    {analytic β : ℕ → ℝ} {K fee : ℕ → Fin 4 → ℝ≥0}
    (reader : EndpointCorrectionOrderReader A B orders c s hs g Fstar μ L α h analytic ρ hρ)
    (reference : EndpointReferenceTable A B c s Fstar analytic ρ hρ)
    (rows : InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice))
    (component : FeedbackSourceComponentSolves A B orders g Fstar μ c s hs K fee analytic β ρ hρ h hp hsmall L α rowPrice) :
    ReachableQuarticComponentSupply A c s hs B.block g Fstar ((s:ℝ)*μ) K fee β
      (finiteExitCap A B analytic ρ hρ) ρ (PhysicalIterationState.first h hp hsmall) := by
  intro r p reached standard entry below
  have amplitude : p.amplitude≤h := reached_weight_amplitude_le_initial (A:=A) (B:=B)
    (c:=c) (s:=s) (hs:=hs) (g:=g) (Fstar:=Fstar) (μ:=μ) (ρ:=ρ) (hρ:=hρ)
    (h:=h) (hp:=hp) (hsmall:=hsmall) (analytic:=analytic) (β:=β)
    (record:=ExecutedQuarticWeights A c s hs B.block g Fstar ((s:ℝ)*μ) K fee β)
    (r:=r) (p:=p) reached
  have source : PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ r (orders r) p :=
    reader r p standard amplitude entry below.le
  have incoming : IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p :=
    reference.at_amplitude (r:=r) (p:=p) rows amplitude entry
  exact component r p reached standard entry below source incoming

/-- The component solver supplies the prices for its selected fields at the
same reached state and with the same source rows. -/
theorem FeedbackPricedSourcePreparation.recorded
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {orders : ℕ → ℕ}
    {g : MetricData} {Fstar : M → V} {μ : ℝ} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {ρ : ℝ} {hρ : 0 < ρ} {L α : ℝ}
    (prepared : FeedbackPricedSourcePreparation A B orders g Fstar μ c s hs K fee initial β positive ρ hρ L α) :
    FeedbackSourcePreparation A B orders g Fstar μ c s hs K fee initial β positive ρ hρ L α := by
  let h := installedQuarticAmplitude A B initial ρ hρ
  have seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  obtain ⟨analytic,rowPrice,caps,atZero,same,priced,reference,rows,reader,finish⟩ := prepared
  refine ⟨analytic,rowPrice,caps,atZero,same,priced,reference,rows,reader,?_⟩
  intro component
  have supply := feedback_component_supply_of_readers (A:=A) (B:=B) (orders:=orders) (c:=c) (s:=s)
    (hs:=hs) (g:=g) (Fstar:=Fstar) (μ:=μ) (ρ:=ρ) (hρ:=hρ) (h:=h) (hp:=seed.1)
    (hsmall:=seed.2.1) (K:=K) (fee:=fee) (analytic:=analytic) (β:=β) (L:=L) (α:=α)
    (rowPrice:=rowPrice) reader reference rows component
  exact finish (ReachableQuarticComponentSupply.priced A c s hs B.block g Fstar ((s : ℝ)*μ) supply)

private theorem feedback_series_of_recorded_result
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {orders : ℕ → ℕ}
    {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s:ℝ)≤1} {g : MetricData} {Fstar : M → V}
    {μ ρ h L α rowPrice : ℝ} {hp : 0<h} {hsmall : h<1} {hρ : 0<ρ}
    {analytic β : ℕ → ℝ} {K fee : ℕ → Fin 4 → ℝ≥0}
    (reader : EndpointCorrectionOrderReader A B orders c s hs g Fstar μ L α h analytic ρ hρ)
    (reference : EndpointReferenceTable A B c s Fstar analytic ρ hρ)
    (rows : InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice))
    (recorded : RecordedWeightResult A c s hs B.block g Fstar K fee β
      (finiteExitCap A B analytic ρ hρ) ρ μ h hp hsmall) :
    FeedbackExecutedSourceSeries A B orders g Fstar μ c s hs K fee analytic β ρ hρ h hp hsmall L α rowPrice := by
  obtain ⟨H,W,weights,displacement,witness⟩ :=
    RecordedWeightResult.packetSeries A c s hs B.block g Fstar recorded
  refine ⟨H,W,?_,displacement,witness⟩
  intro j
  exact ⟨reader.on_run (β:=β) (hp:=hp) (hsmall:=hsmall) H j,
    reference.full_on_weight_run (hs:=hs) (g:=g) (σ:=(s:ℝ)*μ) (β:=β)
      (hp:=hp) (hsmall:=hsmall) rows H j,weights j⟩

/-- Use the paid weights at the cap chosen by the installation. The measured rows
and order reader in the resulting series belong to this same preparation. -/
theorem FeedbackSourcePreparation.with_reachable_prices {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {g auxiliary : MetricData} {R : V →L[ℝ] E a} {cb db reserve L α ρ : ℝ}
    {hρ : 0 < ρ} {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {F P : ℕ → M → V} {m : ℕ} {slope : ℕ → ℝ} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {μ LW αW : ℝ}
    (prepared : FeedbackSourcePreparation A B orders g (F m) μ c s hs K fee initial β positive ρ hρ L α)
    (useSeries : WaveformPricedEvaluator A B g auxiliary R (cb/2) (db/2) reserve K fee) (within : ρ ≤ reserve)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (smooth : ContMDiff IM IV ∞ (F m))
    (height : WaveformInstalledHeight auxiliary R F P m s slope μ cb db)
    (entered : WaveformWeightEntrance A B g (F m) μ c s hs initial positive ρ hρ LW αW) :
    FeedbackPricedSourcePreparation A B orders g (F m) μ c s hs K fee initial β positive ρ hρ L α := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let h := installedQuarticAmplitude A B initial ρ hρ
  have seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  obtain ⟨analytic,rowPrice,caps,atZero,same,priced,reference,rows,reader,_⟩ := prepared
  refine ⟨analytic,rowPrice,caps,atZero,same,priced,reference,rows,reader,?_⟩
  intro supply
  have entrance := (entered.2 analytic atZero (fun r ↦ (caps r).2)).2.1
  obtain ⟨_,_,_,_,_,projected⟩ := height
  have paidHeight : Reference.Draft.heightMargins (R ∘ F m) (fun x y ↦ (riemannianEDist IM x y).toReal)
      (cb/2) (db/2) := by
    simpa only [installedPosition,Pi.zero_apply,Pi.smul_apply,smul_zero,Pi.add_apply,add_zero,Function.comp_def] using projected
  have recorded := useSeries ρ hρ within analytic β (fun r ↦ (caps r).1) hβ₀ hβ (F m) smooth
    c s hs μ hμ hμ₁ h seed.1 seed.2.1 entrance paidHeight supply
  exact feedback_series_of_recorded_result (A:=A) (B:=B) (orders:=orders) (c:=c) (s:=s)
    (hs:=hs) (g:=g) (Fstar:=F m) (μ:=μ) (ρ:=ρ) (hρ:=hρ) (h:=h) (hp:=seed.1)
    (hsmall:=seed.2.1) (K:=K) (fee:=fee) (analytic:=analytic) (β:=β) (L:=L) (α:=α)
    (rowPrice:=rowPrice) reader reference rows recorded

/-- The same finite waveform path supplies all early rows. The recorded
continuation consumes the stronger order reader without electing new
blocks, changing the installation or resetting its first amplitude. -/
theorem feedback_source_preparation_of_installation {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {orders : ℕ → ℕ} {g auxiliary : MetricData} {R : V →L[ℝ] E a} {cb db reserve L α firstCap ρ : ℝ}
    {hρ : 0 < ρ} {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {LW αW : ℝ}
    (useSeries : WaveformRecordedEvaluator A B g auxiliary R (cb/2) (db/2) reserve K fee) (within : ρ ≤ reserve)
    (quoteSource : FeedbackFiniteSourceQuote A B orders g L α firstCap ρ hρ)
    (positive : ∀ r, 0 < initial r) (firstSmall : initial 0 ≤ firstCap)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    (F P : ℕ → M → V) (m : ℕ) (slope : ℕ → ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (raw : ContMDiff IM IV ∞ (F 0))
    (smooth : ∀ i < m, ContMDiff IM IV ∞ (P i))
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i)
    (height : WaveformInstalledHeight auxiliary R F P m s slope μ cb db)
    (entered : WaveformWeightEntrance A B g (F m) μ c s hs initial positive ρ hρ LW αW)
    (low : NativeReferenceSecondThird A c s (1/2) (F m))
    (rawJets : NativeSourcePositiveJets A (F 0) μ (installedQuarticAmplitude A B initial ρ hρ) (orders 0+1) s)
    (quarters : ∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 2 ≤ k → k ≤ orders 0 →
      ((installedQuarticAmplitude A B initial ρ hρ)^(B.block 0).ε)^(k-1)*
        ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤ referenceJetStageQuarter m (slope i)) :
    FeedbackSourcePreparation A B orders g (F m) μ c s hs K fee initial β positive ρ hρ L α := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let h := installedQuarticAmplitude A B initial ρ hρ
  have seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
  have original := (entered.2 initial rfl (fun _ ↦ le_rfl)).2.1
  have endSmooth := installed_maps_smooth F P m s slope raw smooth step m le_rfl
  obtain ⟨analytic,priceTail,sameStart,sameAmplitude,reference,reader⟩ :=
    quoteSource initial positive firstSmall F P m slope c s hs μ hμ hμ1 raw smooth step original low rawJets quarters
  obtain ⟨rowPrice,rowPositive,rows⟩ := exists_measured_installed_reference_rows A B.block c s (F m) endSmooth
    seed.1.le seed.2.1.le
  refine ⟨analytic,rowPrice,priceTail,sameStart,sameAmplitude,rowPositive,reference,rows,reader,?_⟩
  intro component
  let cap := finiteExitCap A B analytic ρ hρ
  let σ := (s : ℝ)*μ
  let start := PhysicalIterationState.first (n := n) (M := M) h seed.1 seed.2.1
  have supply : ReachableQuarticComponentSupply A c s hs B.block g (F m) σ K fee β cap ρ start := by
    exact feedback_component_supply_of_readers (A:=A) (B:=B) (orders:=orders) (c:=c) (s:=s)
      (hs:=hs) (g:=g) (Fstar:=F m) (μ:=μ) (ρ:=ρ) (hρ:=hρ) (h:=h) (hp:=seed.1)
      (hsmall:=seed.2.1) (K:=K) (fee:=fee) (analytic:=analytic) (β:=β) (L:=L) (α:=α)
      (rowPrice:=rowPrice) reader reference rows component
  have entrance := (entered.2 analytic sameStart (fun r ↦ (priceTail r).2)).2.1
  obtain ⟨_,_,_,_,_,projected⟩ := height
  have paidHeight : Reference.Draft.heightMargins (R ∘ F m) (fun x y ↦ (riemannianEDist IM x y).toReal)
      (cb/2) (db/2) := by
    simpa only [installedPosition,Pi.zero_apply,Pi.smul_apply,smul_zero,Pi.add_apply,add_zero,Function.comp_def] using projected
  have recorded := useSeries ρ hρ within analytic β (fun r ↦ (priceTail r).1) hβ₀ hβ (F m) endSmooth
    c s hs μ hμ hμ1 h seed.1 seed.2.1 entrance paidHeight supply
  exact feedback_series_of_recorded_result (A:=A) (B:=B) (orders:=orders) (c:=c) (s:=s)
    (hs:=hs) (g:=g) (Fstar:=F m) (μ:=μ) (ρ:=ρ) (hρ:=hρ) (h:=h) (hp:=seed.1)
    (hsmall:=seed.2.1) (K:=K) (fee:=fee) (analytic:=analytic) (β:=β) (L:=L) (α:=α)
    (rowPrice:=rowPrice) reader reference rows recorded

end Series

section Waveforms

variable [CompactSpace M] [T2Space M]
variable {Ord Res Ax Mode Site Reg Donor Copy Labels Harm Channel Leaves : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy] [Fintype Labels] [Fintype Leaves]
variable {«W» : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup («W» x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ («W» x)]
  [∀ x : CriticalEmbedding.E n, CompleteSpace («W» x)]

/-- A finite return count is fixed at each block before the installation.
All later material windows use the same prepaid first order, while the
recorded source retains the complete table of future feedback orders. -/
def FeedbackSourceInstallationPlanWith (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (B : PhysicalTransferBlocks A) (returns : ℕ → ℕ) (R : V →L[ℝ] E a) (cb db : ℝ)
    (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
    (m : ℕ) (rFinal : ℝ) (ratio : ℕ → ℝ)
    (prepare : ∀ (c : «ι» → X) (s : Scale), (s : ℝ) ≤ 1 → (M → V) → ℝ → Prop) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  let h := installedQuarticAmplitude A B initial ρ hρ
  let orders := fun r ↦ (B.block (r+1)).grade+3+returns r
  let J := orders 0
  ∃ C : ℝ, 1 ≤ C ∧ ∀ hist : Labels → HistoryPrices, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (strong : Leaves → StrongPositionMaterial n Harm Channel) (anchorFee : Labels → ℝ≥0),
    ∃ price a₀ : ℝ, 0 < price ∧ 0 < a₀ ∧ ∀ a' : ℝ, 0 < a' → a' ≤ a₀ →
    ∀ (hn : 7 ≤ n) (g' : MetricData) (b : M → E (2*n+1)) (δgraph : ℝ)
      (f fRef u : M → E (2*n-1)) (H : Debit) (Cgraph aGraph η : ℝ),
      PhysicalSpraySource hn g g' b δgraph f fRef u H Cgraph aGraph η →
      ∀ (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1),
      RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δgraph u b) (a'*rFinal) h (J+1) s →
      ∀ (F P : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ),
      F 0 = initialCriticalGraph hn δgraph u b → Reference.Draft.heightMargins (R ∘ F 0) distance cb db →
      (∀ i < m, slope i = a'*ratio i) → (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
      (∀ x v w, (∑ i ∈ Finset.range m, «D» i x v w) = H x v w) →
      (∀ i < m, ContMDiff IM IV ∞ (P i)) → (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
      (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
        AnchoredTerminalObservation (W := «W») (Donor := Donor) (Copy := Copy) T data S hist anchorFee (B.block 0).grade
          J C δ a' F «D» slope i (A.chart j) (c j) s z ∨
        StrongPositionObservation strong J (F i) (F (i+1)) (slope i) (A.chart j) (c j) s z ∧
        let Z := ((s : ℝ)*slope i) • P i
        ∀ k ≤ (B.block 0).grade,
          ‖iteratedFDeriv ℝ k (nativeStagePairing (F i) Z (A.chart j) (c j) s) z‖ ≤
            (a'*rFinal)^2*((h/4)/((m:ℝ)+1)) ∧
          ‖iteratedFDeriv ℝ k ((1/2 : ℝ) • nativeStagePairing Z Z (A.chart j) (c j) s -
            nativeInstallationDebit («D» i) (A.chart j) (c j) s) z‖ ≤ (a'*rFinal)^2*((h/4)/((m:ℝ)+1))) →
      FiniteInstallationNativeSteps A F m (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ price) ∧
      WaveformInstalledHeight auxiliary R F P m s slope (a'*rFinal) cb db ∧
      prepare c s hs (F m) (a'*rFinal)

/-- The component evaluator uses the measured source from the selected installation. -/
def FeedbackSourceInstallationPlan (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (B : PhysicalTransferBlocks A) (returns : ℕ → ℕ) (R : V →L[ℝ] E a) (cb db L α : ℝ)
    (K fee : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r) (ρ : ℝ) (hρ : 0 < ρ)
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
    (m : ℕ) (rFinal : ℝ) (ratio : ℕ → ℝ) : Prop :=
  FeedbackSourceInstallationPlanWith
    (Donor:=Donor) (Copy:=Copy) (Leaves:=Leaves) (Harm:=Harm) (Channel:=Channel)
    g auxiliary A B returns R cb db initial ρ hρ T data S m rFinal ratio fun c s hs F μ ↦
      FeedbackSourcePreparation A B (fun r ↦ (B.block (r+1)).grade+3+returns r)
        g F μ c s hs K fee initial β positive ρ hρ L α

/-- The price evaluator consumes four weights on the actual reached prefixes. -/
def FeedbackPricedSourceInstallationPlan (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (B : PhysicalTransferBlocks A) (returns : ℕ → ℕ) (R : V →L[ℝ] E a) (cb db L α : ℝ)
    (K fee : ℕ → Fin 4 → ℝ≥0) (initial β : ℕ → ℝ) (positive : ∀ r, 0 < initial r) (ρ : ℝ) (hρ : 0 < ρ)
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
    (m : ℕ) (rFinal : ℝ) (ratio : ℕ → ℝ) : Prop :=
  FeedbackSourceInstallationPlanWith
    (Donor:=Donor) (Copy:=Copy) (Leaves:=Leaves) (Harm:=Harm) (Channel:=Channel)
    g auxiliary A B returns R cb db initial ρ hρ T data S m rFinal ratio fun c s hs F μ ↦
      FeedbackPricedSourcePreparation A B (fun r ↦ (B.block (r+1)).grade+3+returns r)
        g F μ c s hs K fee initial β positive ρ hρ L α

/-- Keep the amplitude cap, stage price and performed maps when using the
component interface. -/
theorem FeedbackPricedSourceInstallationPlan.recorded
    {g auxiliary : MetricData} {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {returns : ℕ → ℕ} {R : V →L[ℝ] E a} {cb db L α : ℝ} {K fee : ℕ → Fin 4 → ℝ≥0}
    {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r} {ρ : ℝ} {hρ : 0 < ρ}
    {T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»}
    {data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X}
    {S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l)}
    {m : ℕ} {rFinal : ℝ} {ratio : ℕ → ℝ}
    (plan : FeedbackPricedSourceInstallationPlan
      (Donor:=Donor) (Copy:=Copy) (Leaves:=Leaves) (Harm:=Harm) (Channel:=Channel)
      g auxiliary A B returns R cb db L α K fee initial β positive ρ hρ T data S m rFinal ratio) :
    FeedbackSourceInstallationPlan
      (Donor:=Donor) (Copy:=Copy) (Leaves:=Leaves) (Harm:=Harm) (Channel:=Channel)
      g auxiliary A B returns R cb db L α K fee initial β positive ρ hρ T data S m rFinal ratio := by
  obtain ⟨C,hC,buy⟩ := plan
  refine ⟨C,hC,?_⟩
  intro hist
  obtain ⟨δ,hδ,h1,windows⟩ := buy hist
  refine ⟨δ,hδ,h1,?_⟩
  intro strong anchorFee
  obtain ⟨price,a₀,hprice,ha₀,run⟩ := windows strong anchorFee
  refine ⟨price,a₀,hprice,ha₀,?_⟩
  intro a' ha bound hn g' b δgraph f fRef u H Cgraph aGraph η src c s hs graph F P «D» slope
    start rawHeight prices step split regular debits operations
  obtain ⟨steps,height,prepared⟩ := run a' ha bound hn g' b δgraph f fRef u H Cgraph aGraph η src
    c s hs graph F P «D» slope start rawHeight prices step split regular debits operations
  exact ⟨steps,height,FeedbackPricedSourcePreparation.recorded prepared⟩

/-- The actual installed endpoint pays every first finite feedback row.
The number of returns, atlas prices and first allowance are fixed before
the material amplitude; no new source or height witness is postulated
after the waveform operation has been chosen. -/
theorem exists_anchored_feedback_priced_source_endpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price L α : ℝ, 0 < price ∧ 0 < L ∧ 0 < α ∧
      ∀ {a : ℕ} (R : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ radius : ℝ, 0 < radius ∧ (‖R‖*price)*radius < cb/2 ∧ 2*((‖R‖*price)*radius) < db/2 ∧
      ∀ (returns : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0), ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        (∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3+returns r)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius → ∃ firstCap : ℝ, 0 < firstCap ∧
        ∀ (request β : ℕ → ℝ) (requestPos : ∀ r, 0 < request r), (∀ r, 0 ≤ β r) →
          (∀ r, 2*β r ≤ blockExponent r/4096) →
        let initial := weightInitialAllowance request firstCap
        ∀ (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
          (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
          (m : ℕ) (rFinal : ℝ), 0 < rFinal → (∀ l, 0 < (data l).terminalRatio) →
          ∀ ratio : ℕ → ℝ, (∀ i < m, 0 < ratio i) →
            ∃ positive : ∀ r, 0 < initial r, FeedbackPricedSourceInstallationPlan
              (Donor := Donor) (Copy := Copy) (Leaves := Leaves) (Harm := Harm) (Channel := Channel)
              g auxiliary A B returns R cb db L α K fee initial β positive ρ hρ T data S m rFinal ratio := by
  obtain ⟨price,hprice,reserveFor⟩ := exists_uniform_waveform_priced_evaluator g auxiliary A hA
  obtain ⟨L,α,sourceRad,hL,hα,sourcePos,_,sources⟩ := exists_feedback_finite_source_quote A hA g
  obtain ⟨metricCap,metricPos,_,metric,guards⟩ := exists_prepaid_weight_geometry g A
  obtain ⟨LW,αW,weightRad,_,_,weightPos,_,guard⟩ := guards (1/2)
  refine ⟨price,L,α,hprice,hL,hα,?_⟩
  intro a R cb db hcb hdb
  obtain ⟨reserve,hres,chord,value,useSeries⟩ := reserveFor R (half_pos hcb) (half_pos hdb)
  let radius := min reserve (min sourceRad weightRad)
  have radReserve : radius ≤ reserve := min_le_left _ _
  have coeff : 0 ≤ ‖R‖*price := mul_nonneg (norm_nonneg _) hprice.le
  have smaller := mul_le_mul_of_nonneg_left radReserve coeff
  refine ⟨radius,lt_min hres (lt_min sourcePos weightPos),smaller.trans_lt chord,?_,?_⟩
  · linarith only [smaller,value]
  intro returns K fee
  obtain ⟨B,shape,observed⟩ := exists_feedback_quartic_blocks A returns K fee
  let orders := fun r ↦ (B.block (r+1)).grade+3+returns r
  have grow (r : ℕ) : (B.block r).grade ≤ (B.block (r+1)).grade := by
    rw [(shape r).1,(shape (r+1)).1]
    exact physicalOutputGrade_mono r
  have enough (r : ℕ) : (B.block (r+1)).grade ≤ orders r := by dsimp [orders]; omega
  have smallObservation (r : ℕ) : CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3) := by
    intro c s hs i z hz
    exact (observed r c s hs i z hz).lower_grade (by omega)
  have serve := useSeries K fee B shape smallObservation
  refine ⟨B,shape,observed,?_⟩
  intro ρ hρ small
  have lowReserve := small.trans radReserve
  have lowSource := small.trans ((min_le_right reserve (min sourceRad weightRad)).trans (min_le_left _ _))
  have lowWeight := small.trans ((min_le_right reserve (min sourceRad weightRad)).trans (min_le_right _ _))
  obtain ⟨sourceCap,hsource,quoteSource⟩ := sources ρ hρ lowSource B orders grow enough observed
  let firstCap := min metricCap sourceCap
  have firstPos : 0 < firstCap := lt_min metricPos hsource
  refine ⟨firstCap,firstPos,?_⟩
  intro request β requestPos hβ₀ hβ initial T data S m rFinal hf ht ratio hr
  have positive : ∀ r, 0 < initial r := weightInitialAllowance_pos requestPos firstPos
  have capped (r : ℕ) : initial r ≤ metricCap := (min_le_right _ firstCap).trans (min_le_left _ _)
  have paidFirst : initial 0 ≤ sourceCap := (min_le_right _ firstCap).trans (min_le_right _ _)
  refine ⟨positive,?_⟩
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let h := installedQuarticAmplitude A B initial ρ hρ
  let allOrders := fun r ↦ (B.block (r+1)).grade+3+returns r
  let J := allOrders 0
  have enoughFirst : (B.block 1).grade ≤ J := by dsimp [J,allOrders]; omega
  have two : 2 ≤ J := by dsimp [J,allOrders]; omega
  obtain ⟨C,hC,windows⟩ := exists_anchored_waveform_height_endpoint_at_order
    (W := «W») (Donor := Donor) (Copy := Copy) (Harm := Harm) (Channel := Channel) (Leaves := Leaves)
    g auxiliary A metric guard B J enoughFirst two initial positive capped ρ hρ lowWeight
    R cb db hcb hdb T data S m hf ht ratio hr
  refine ⟨C,hC,?_⟩
  intro hist
  obtain ⟨δ,hδ,h1,materials⟩ := windows hist
  refine ⟨δ,hδ,h1,?_⟩
  intro strong anchorFee
  obtain ⟨stagePrice,a₀,hsPrice,ha₀,perform⟩ := materials strong anchorFee
  refine ⟨stagePrice,min a₀ (1/rFinal),hsPrice,lt_min ha₀ (one_div_pos.mpr hf),?_⟩
  intro a' ha bound hn g' b δgraph f fRef u H Cgraph aGraph η src c s hs graph F P «D» slope
    start rawHeight prices step split regular debits operations
  have stageGrade : (B.block 0).grade ≤ (B.block 1).grade+1 := by
    have first : (B.block 0).grade ≤ (B.block 1).grade := by simpa only [Nat.zero_add] using grow 0
    exact first.trans (Nat.le_succ _)
  obtain ⟨steps,height,entered,low,quarters⟩ := perform a' ha (bound.trans (min_le_left _ _)) hn g' b δgraph
    f fRef u H Cgraph aGraph η src stageGrade c s hs graph F P «D» slope start rawHeight prices step split regular debits operations
  have μsmall : a'*rFinal ≤ 1 := (le_div_iff₀ hf).mp (bound.trans (min_le_right _ _))
  have raw : ContMDiff IM IV ∞ (F 0) := by rw [start]; exact src.raw.graphSmooth
  have rawJets : NativeSourcePositiveJets A (F 0) (a'*rFinal) h (orders 0+1) s := by
    rw [start]
    exact graph.graphJets
  have prepared := feedback_source_preparation_of_installation (WaveformPricedEvaluator.recorded serve)
    lowReserve quoteSource positive paidFirst hβ₀ hβ F P m slope c s hs (a'*rFinal)
    (mul_pos ha hf) μsmall raw regular step height entered low rawJets quarters
  have smooth := installed_maps_smooth F P m s slope raw regular step m le_rfl
  exact ⟨steps,height,FeedbackSourcePreparation.with_reachable_prices prepared serve lowReserve hβ₀ hβ
    (mul_pos ha hf) μsmall smooth height entered⟩

/-- The component endpoint is obtained on the same blocks and performed waveform. -/
theorem exists_anchored_feedback_source_endpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price L α : ℝ, 0 < price ∧ 0 < L ∧ 0 < α ∧
      ∀ {a : ℕ} (R : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ radius : ℝ, 0 < radius ∧ (‖R‖*price)*radius < cb/2 ∧ 2*((‖R‖*price)*radius) < db/2 ∧
      ∀ (returns : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0), ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        (∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3+returns r)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius → ∃ firstCap : ℝ, 0 < firstCap ∧
        ∀ (request β : ℕ → ℝ) (requestPos : ∀ r, 0 < request r), (∀ r, 0 ≤ β r) →
          (∀ r, 2*β r ≤ blockExponent r/4096) →
        let initial := weightInitialAllowance request firstCap
        ∀ (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) «W»)
          (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X) (S : ∀ l, FourPartEntryMaterial (W := «W») (T l) (data l))
          (m : ℕ) (rFinal : ℝ), 0 < rFinal → (∀ l, 0 < (data l).terminalRatio) →
          ∀ ratio : ℕ → ℝ, (∀ i < m, 0 < ratio i) →
            ∃ positive : ∀ r, 0 < initial r, FeedbackSourceInstallationPlan
              (Donor := Donor) (Copy := Copy) (Leaves := Leaves) (Harm := Harm) (Channel := Channel)
              g auxiliary A B returns R cb db L α K fee initial β positive ρ hρ T data S m rFinal ratio := by
  obtain ⟨price,L,α,hprice,hL,hα,reserves⟩ := exists_anchored_feedback_priced_source_endpoint
    (W:=«W») (Ord:=Ord) (Res:=Res) (Ax:=Ax) (Mode:=Mode) (Site:=Site) (Reg:=Reg)
    (Donor:=Donor) (Copy:=Copy) (Labels:=Labels) (Harm:=Harm) (Channel:=Channel) (Leaves:=Leaves)
    g auxiliary A hA
  refine ⟨price,L,α,hprice,hL,hα,?_⟩
  intro a R cb db hcb hdb
  obtain ⟨radius,hr,chord,value,blocks⟩ := reserves R hcb hdb
  refine ⟨radius,hr,chord,value,?_⟩
  intro returns K fee
  obtain ⟨B,shape,observed,caps⟩ := blocks returns K fee
  refine ⟨B,shape,observed,?_⟩
  intro ρ hρ small
  obtain ⟨firstCap,positiveCap,plans⟩ := caps ρ hρ small
  refine ⟨firstCap,positiveCap,?_⟩
  intro request β hrequest hβ₀ hβ initial T data S m rFinal hf ht ratio hr
  obtain ⟨positive,plan⟩ := plans request β hrequest hβ₀ hβ T data S m rFinal hf ht ratio hr
  exact ⟨positive,FeedbackPricedSourceInstallationPlan.recorded plan⟩

end Waveforms

end CriticalEmbedding.Endpoint

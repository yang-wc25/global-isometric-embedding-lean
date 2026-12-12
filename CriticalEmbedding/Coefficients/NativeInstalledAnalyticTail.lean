import CriticalEmbedding.Installation.FiniteStageMetricBudget
import CriticalEmbedding.Coefficients.NativeFundedPolarChartCover
import CriticalEmbedding.Endpoint.ImmersedWeightEndpoint
import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages

/-! The high and low analytic source class at the actual physical
reference. The first entrance, its radius and the incoming cap are
preserved when the later coefficient and reference prices are joined. -/

noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology NNReal Bundle Manifold

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 GlobalEmbedding.Offline

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2100) analyticTailFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

local notation "X" => CriticalEmbedding.E n
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
local notation "Rad" => {r : ℝ // 0<r}

/-- The geometric scale and F are named before the analytic tail
is refined. Both component prices are paid on exactly this reference. -/
def OriginalAnalyticRefinement {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
    (B : PhysicalTransferBlocks atlas) (g : Draft.Metric n M) (F : M → Target) (c : «ι» → X)
    (e : Rad) (small : (e:ℝ)≤1) (μ L α room : ℝ) (pos : 0<room) (initial : ℕ → ℝ) : Prop :=
  let h := installedQuarticAmplitude atlas B initial room pos
  ∃ analytic : ℕ → ℝ,(∀ j,0<analytic j ∧ analytic j ≤ initial j) ∧ analytic 0=initial 0 ∧
    installedQuarticAmplitude atlas B analytic room pos=h ∧
    EndpointReferenceTable atlas B c e F analytic room pos ∧
    ∀ j (p : State),PhysicalIterationStandard atlas c e small B.block g F ((e:ℝ)*μ) j p →
      p.amplitude≤h → p.amplitude≤finiteExitCap atlas B analytic room pos j → ‖p.low atlas c e‖≤room →
      PhysicalAnalyticState atlas c e B.block g F μ L α room j p

/-- The original family is elected once. Its receipt can be applied to
any particular measured physical map and entrance without reselecting
a graph, parameter, scale or chart center. -/
theorem prepaid_measured_analytic_refinement {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i w,|atlas.cutoff i w|≤1) (g : Draft.Metric n M) :
    ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
    ∀ room : ℝ,∀ pos : 0<room,room≤radius → ∀ (B : PhysicalTransferBlocks atlas),
      (∀ j,(B.block j).grade≤(B.block (j+1)).grade) →
      (∀ (c : «ι» → X) (e : Rad) (small : (e:ℝ)≤1) j i y,y∈atlas.observationSet c e i →
        ExitObservation (TransferAtlas.ofBufferedScalarAtlas atlas c e small) (B.block j)
          (B.block (j+1)).grade (atlas.nativeCharts c e i) y) →
      ∃ cap>(0:ℝ),WeightMetricAllowance g atlas cap ∧
      ∀ (initial : ℕ → ℝ) (paid : ∀ j,0 < initial j),initial 0≤cap →
      ∀ (F : M → Target) (c : «ι» → X) (e : Rad) (small : (e:ℝ)≤1) (μ : ℝ),0<μ → μ≤1 →
        ContMDiff IM 𝓘(ℝ,Target) ∞ F →
        let h := installedQuarticAmplitude atlas B initial room pos
        let seed := installedQuarticAmplitude_spec atlas B initial paid room pos
        let start := PhysicalIterationState.first (n:=n) (M:=M) h seed.1 seed.2.1
        BlockEntrance (PhysicalIterationStandard atlas c e small B.block g F ((e:ℝ)*μ))
          PhysicalIterationState.amplitude (PhysicalIterationState.low atlas c e) 0
          (finiteExitCap atlas B initial room pos) room 0 start →
        NativeReferenceSecondThird atlas c e (1/2) F →
        (∀ i j,2≤j → j≤(B.block 1).grade → ∀ y∈atlas.observationSet c e i,
          (h^(B.block 0).ε)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas c e F i)) y‖≤1/2) →
        OriginalAnalyticRefinement atlas B g F c e small μ L α room pos initial := by
  obtain ⟨L,α,radius,hL,hα,hr,h1,bookTail⟩ := exists_prepaid_physicalAnalyticClass atlas hA g (1/2)
  obtain ⟨mc,hm,_,metric,_⟩ := exists_prepaid_weight_geometry g atlas
  refine ⟨L,α,radius,hL,hα,hr,h1,?_⟩
  intro room pos within B graded observe
  obtain ⟨firstCap,firstPos,applyClass⟩ := bookTail room pos within (B.block 0) (B.block 1).grade
  let cap := min mc firstCap
  have hc : 0<cap := lt_min hm firstPos
  have startsMetric : WeightMetricAllowance g atlas cap := by
    intro c e hs family F μ hμ unit j state st bound
    exact metric c e hs family F μ hμ unit j state st (bound.trans (min_le_left _ _))
  refine ⟨cap,hc,startsMetric,?_⟩
  intro initial paid booked F c e small μ μpos μunit smooth h seed start entrance source half
  let original := finiteExitCap atlas B initial room pos
  have originalPos (j : ℕ) : 0<original j := (finiteExitCap_spec atlas B c e small initial paid room pos j).1
  have originalZero : original 0≤firstCap :=
    (finiteExitCap_le_uniform atlas B initial room pos 0).trans
      ((min_le_left _ _).trans (booked.trans (min_le_right mc firstCap)))
  have policy := physicalInitialAmplitude_spec atlas B.block original room pos originalPos
  have chosen := applyClass original originalPos originalZero B.block rfl rfl graded c e small
    (observe c e small) F smooth source μ μpos μunit
  obtain ⟨_,sourceCap,sourcePay,_,sourceZero,_,_,sourceClass⟩ := chosen
    ⟨⟨entrance.1,entrance.2.1,entrance.2.2.1,policy.2.2,entrance.2.2.2.2⟩,by
      intro amp u ha hin hu hu1 i j hj hnext y hy
      have w : u*amp^(B.block 0).ε ≤ (installedQuarticAmplitude atlas B initial room pos)^(B.block 0).ε :=
        (mul_le_of_le_one_left (Real.rpow_nonneg ha.le _) hu1).trans
          (Real.rpow_le_rpow ha.le hin (B.block 0).ε_pos.le)
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hu.le (Real.rpow_nonneg ha.le _))
        w (j-1)) (norm_nonneg _)).trans (half i j hj hnext y hy)⟩
  obtain ⟨refCap,refPos,refZero,refPay,_,refTable⟩ :=
    exists_refined_endpoint_reference_tail atlas B c e F smooth initial paid room pos
  let joint := fun r : ℕ => if r=0 then refCap r else min (refCap r) (sourceCap r)
  have atZero : joint 0=initial 0 := by simpa [joint] using refZero
  have below (r : ℕ) : joint r≤refCap r := by by_cases h : r=0 <;> simp [joint,h]
  refine ⟨joint,fun r => ⟨?_,(below r).trans (refPay r)⟩,atZero,
    installedQuarticAmplitude_initial_congr atlas B joint initial room pos atZero,?_,?_⟩
  · by_cases h : r=0
    · simpa [joint,h] using refPos 0
    · simpa [joint,h] using lt_min (refPos r) (sourcePay r).1
  · intro r amp u ha entry hu unit i j hj hgrade y hy
    exact refTable r amp u ha (entry.trans (finiteExitCap_mono atlas B joint refCap room pos below (r+1)))
      hu unit i j hj hgrade y hy
  · intro j p st smallAmp entry low
    refine sourceClass j p st ?_ low
    by_cases h : j=0
    · subst j
      rw [sourceZero]
      exact smallAmp
    · have paySource : joint j≤sourceCap j := by simpa [joint,h] using min_le_right (refCap j) (sourceCap j)
      exact entry.trans ((finiteExitCap_le_uniform atlas B joint room pos j).trans (min_le_min paySource le_rfl))

-- The two installation predicates are unfolded here so the analytic estimates
-- can be applied before choosing a particular first-table construction.
private abbrev analyticMetricStart {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
    {g : Draft.Metric n M} {h₇ : 7≤n} {blocks : PhysicalTransferBlocks atlas}
    {analytic : ℕ → ℝ} {hα : ∀ j,0<analytic j} {guard : ℝ} {hg : 0<guard}
    (height₀ : M → CriticalEmbedding.E Q) (cb₀ db₀ : ℝ)
    (last : M → Target) (r₀ : Rad) (slope₀ : ℝ) : Prop :=
  let entry := installedQuarticAmplitude atlas blocks analytic guard hg
  let entrySpec := installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
  let start₀ := PhysicalIterationState.first (n := n) (M := M) entry entrySpec.1 entrySpec.2.1
  ContMDiff IM 𝓘(ℝ,Target) ∞ last ∧ Topology.IsClosedEmbedding last ∧
  (letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
   Draft.heightMargins (criticalHeightReadout n h₇ ∘ last)
     (fun x y : M => (riemannianEDist IM x y).toReal) (cb₀/2) (db₀/2)) ∧
  (∃ I : FiniteInstallationTo g height₀ (criticalHeightReadout n h₇) last (cb₀/2) (db₀/4),2≤I.K) ∧
  ∀ centers : «ι» → X,∃ narrow : (r₀:ℝ)≤1,
    (∀ i y,y∈atlas.observationSet centers r₀ i → ∀ j≤(blocks.block 0).grade,
      ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((r₀:ℝ)*slope₀) last
        (atlas.nativeCharts centers r₀ i)) y‖≤entry) ∧
    BlockEntrance (PhysicalIterationStandard atlas centers r₀ narrow blocks.block g last ((r₀:ℝ)*slope₀))
      PhysicalIterationState.amplitude (PhysicalIterationState.low atlas centers r₀) 0
      (finiteExitCap atlas blocks analytic guard hg) guard 0 start₀ ∧
    CurrentPhysicalEllipticity g last ∧ start₀.low atlas centers r₀=0 ∧ ‖start₀.low atlas centers r₀‖<guard

private abbrev analyticFirstTables {ι₀ : Type*} [Fintype ι₀] {atlas₀ : BufferedScalarAtlas ι₀ n M}
    (B₀ : PhysicalTransferBlocks atlas₀) (g' : Draft.Metric n M)
    (h : 7≤n) (height₀ : M → CriticalEmbedding.E Q) (cb₀ db₀ : ℝ) : Prop :=
  ∀ cap>(0:ℝ), WeightMetricAllowance g' atlas₀ cap →
    ∀ (request : ℕ → ℝ), (∀ j,0<request j) → ∀ (room : ℝ) (positive : 0<room),
      let allow := weightInitialAllowance request cap
      ∃ hp : ∀ j,0<allow j,∀ bound>(0:ℝ),∃ (F : M → Target) (r : Rad) (μ : ℝ),
        (r:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
        analyticMetricStart (g:=g') (h₇:=h) (blocks:=B₀) (analytic:=allow) (hα:=hp)
          (guard:=room) (hg:=positive) height₀ cb₀ db₀ F r μ ∧
        ∀ centers : ι₀ → CriticalEmbedding.E n,NativeReferenceSecondThird atlas₀ centers r (1/2) F ∧
          ∀ i j,2≤j → j≤(B₀.block 1).grade → ∀ y∈atlas₀.observationSet centers r i,
            ((installedQuarticAmplitude atlas₀ B₀ allow room positive)^(B₀.block 0).ε)^(j-1)*
              ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas₀ centers r F i)) y‖≤1/2

/-- This cap and the coefficient classes are selected before the
request, the graph and its absolute installation width. The actual
elected exit observations are retained for both the source and the
consecutive higher transfer block. -/
theorem prepaid_analytic_first_table {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i w,|atlas.cutoff i w|≤1) (g : Draft.Metric n M) :
    ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
    ∀ room : ℝ,∀ pos : 0<room,room≤radius → ∀ (B : PhysicalTransferBlocks atlas),
      (∀ j,(B.block j).grade≤(B.block (j+1)).grade) →
      (∀ (c : «ι» → X) (e : Rad) (small : (e:ℝ)≤1) j i y,y∈atlas.observationSet c e i →
        ExitObservation (TransferAtlas.ofBufferedScalarAtlas atlas c e small) (B.block j)
          (B.block (j+1)).grade (atlas.nativeCharts c e i) y) →
      ∃ cap>(0:ℝ),WeightMetricAllowance g atlas cap ∧
        ∀ (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q) (cb db : ℝ),
          analyticFirstTables B g h₇ height cb db →
          ∀ request : ℕ → ℝ,(∀ j,0<request j) →
            let initial := weightInitialAllowance request cap
            ∃ hp : ∀ j,0 < initial j,∀ bound>(0:ℝ),∃ (F : M → Target) (e : Rad) (μ : ℝ),
              (e:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
              analyticMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=initial) (hα:=hp)
                (guard:=room) (hg:=pos) height cb db F e μ ∧
              ∀ c : «ι» → X,∃ small : (e:ℝ)≤1,OriginalAnalyticRefinement atlas B g F c e small
                μ L α room pos initial := by
  obtain ⟨L,α,radius,hL,hα,hr,h1,bookTail⟩ := prepaid_measured_analytic_refinement atlas hA g
  refine ⟨L,α,radius,hL,hα,hr,h1,?_⟩
  intro room pos within B graded observe
  obtain ⟨cap,positive,metric,buyTail⟩ := bookTail room pos within B graded observe
  refine ⟨cap,positive,metric,?_⟩
  intro h₇ height cb db starts request requestPos initial
  obtain ⟨paid,elect⟩ := starts cap positive metric request requestPos room pos
  refine ⟨paid,?_⟩
  intro bound hb
  obtain ⟨F,e,μ,inside,μpos,μunit,metricStart,tables⟩ := elect bound hb
  refine ⟨F,e,μ,inside,μpos,μunit,metricStart,?_⟩
  intro c
  obtain ⟨small,_,entrance,_,_,_⟩ := metricStart.2.2.2.2 c
  exact ⟨small,buyTail initial paid (min_le_right _ _) F c e small μ μpos μunit metricStart.1
    entrance (tables c).1 (tables c).2⟩

/-- Later blocks always use the quartic order selected for their original
output grade. The zeroth table uses the order recorded at the first purchase. -/
def firstMeasuredFeedbackOrder {i₀ : Type*} [Fintype i₀] {atlas : BufferedScalarAtlas i₀ n M}
    (B : PhysicalTransferBlocks atlas) (G r : ℕ) : ℕ :=
  let N:=quarticFeedbackOrder (B.block (r+1)).grade (nativeGridFeedbackDepth n r)
  if r=0 then min G N else N

theorem firstMeasuredFeedbackOrder_full {i₀ : Type*} [Fintype i₀] {atlas : BufferedScalarAtlas i₀ n M}
    (B : PhysicalTransferBlocks atlas) {G:ℕ}
    (first:quarticFeedbackOrder (B.block 1).grade (nativeGridFeedbackDepth n 0)≤G) (r:ℕ) :
    firstMeasuredFeedbackOrder B G r=quarticFeedbackOrder (B.block (r+1)).grade (nativeGridFeedbackDepth n r) := by
  by_cases atZero:r=0
  · subst r
    change min G (quarticFeedbackOrder (B.block 1).grade (nativeGridFeedbackDepth n 0)) = _
    exact min_eq_right first
  · simp only [firstMeasuredFeedbackOrder,ite_eq_right atZero]

/-- The reference table, the source class at the three feedback orders, and
the original entrance share the very same tail. Its zeroth slot is fixed. -/
def OriginalFeedbackRefinement {i₀ : Type*} [Fintype i₀] (atlas : BufferedScalarAtlas i₀ n M)
    (B : PhysicalTransferBlocks atlas) (g : Draft.Metric n M) (F : M → Target) (c : i₀ → X)
    (e : Rad) (small : (e:ℝ)≤1) (μ L α room : ℝ) (pos : 0<room) (initial : ℕ → ℝ) (G:ℕ) : Prop :=
  let h:=installedQuarticAmplitude atlas B initial room pos
  ∃ tail:ℕ→ℝ,(∀ r,0<tail r ∧ tail r ≤ initial r) ∧ tail 0=initial 0 ∧
    installedQuarticAmplitude atlas B tail room pos=h ∧
    EndpointReferenceTable atlas B c e F tail room pos ∧
    ∀ r (p:State), PhysicalIterationStandard atlas c e small B.block g F ((e:ℝ)*μ) r p →
      p.amplitude≤h → p.amplitude≤finiteExitCap atlas B tail room pos r → ‖p.low atlas c e‖≤room →
      PhysicalCorrectionOrderAt atlas c e B.block g F μ L α room r
        (firstMeasuredFeedbackOrder B G r) p

theorem OriginalFeedbackRefinement.at_quartic_order {i₀ : Type*} [Fintype i₀]
    {atlas : BufferedScalarAtlas i₀ n M} {B : PhysicalTransferBlocks atlas}
    {g : Draft.Metric n M} {F : M → Target} {c : i₀ → X}
    {e : Rad} {small : (e:ℝ)≤1} {μ L α room : ℝ} {pos : 0<room} {initial : ℕ → ℝ} {G:ℕ}
    (h : OriginalFeedbackRefinement atlas B g F c e small μ L α room pos initial G)
    (first : quarticFeedbackOrder (B.block 1).grade (nativeGridFeedbackDepth n 0)≤G) :
    let h₀:=installedQuarticAmplitude atlas B initial room pos
    ∃ tail:ℕ→ℝ,(∀ r,0<tail r ∧ tail r ≤ initial r) ∧ tail 0=initial 0 ∧
      installedQuarticAmplitude atlas B tail room pos=h₀ ∧
      EndpointReferenceTable atlas B c e F tail room pos ∧
      ∀ r (p:State),PhysicalIterationStandard atlas c e small B.block g F ((e:ℝ)*μ) r p →
        p.amplitude≤h₀ → p.amplitude≤finiteExitCap atlas B tail room pos r → ‖p.low atlas c e‖≤room →
        PhysicalCorrectionOrderAt atlas c e B.block g F μ L α room r
          (quarticFeedbackOrder (B.block (r+1)).grade (nativeGridFeedbackDepth n r)) p := by
  obtain ⟨tail,paid,zero,entry,table,rows⟩:=h
  refine ⟨tail,paid,zero,entry,table,?_⟩
  intro r p st amp cap low
  simpa only [firstMeasuredFeedbackOrder_full B first r] using rows r p st amp cap low

theorem OriginalFeedbackRefinement.ordinary {i₀ : Type*} [Fintype i₀]
    {atlas : BufferedScalarAtlas i₀ n M} {B : PhysicalTransferBlocks atlas}
    {g : Draft.Metric n M} {F : M → Target} {c : i₀ → X}
    {e : Rad} {small : (e:ℝ)≤1} {μ L α room : ℝ} {pos : 0<room} {initial : ℕ → ℝ} {G:ℕ}
    (h : OriginalFeedbackRefinement atlas B g F c e small μ L α room pos initial G) :
    OriginalAnalyticRefinement atlas B g F c e small μ L α room pos initial := by
  obtain ⟨tail,paid,zero,entry,table,rows⟩:=h
  exact ⟨tail,paid,zero,entry,table,fun r p st amp cap low=>(rows r p st amp cap low).1⟩

/-- The fixed metric and block parameters buy the first perturbation threshold
before the amplitude, chart widths, installed reference and its terminal slope.
At later stages the cap may depend on this already attained smooth reference. -/
theorem prepaid_installed_feedback_refinement {i₀ : Type*} [Fintype i₀]
    (atlas : BufferedScalarAtlas i₀ n M) (unit : ∀ i w,|atlas.cutoff i w|≤1)
    (g : Draft.Metric n M) :
    ∃ L α radius:ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
    ∀ room:ℝ,∀ pos:0<room,room≤radius → ∀ (B:PhysicalTransferBlocks atlas),
      (∀ r,(B.block r).grade≤(B.block (r+1)).grade) →
      (∀ r,CorrectionSourceObservation atlas (B.block r)
        (quarticFeedbackOrder (B.block (r+1)).grade (nativeGridFeedbackDepth n r))) →
      ∀ G:ℕ,(B.block 1).grade≤G → ∃ cap>0,WeightMetricAllowance g atlas cap ∧
      ∀ (initial:ℕ→ℝ) (paid:∀ r,0 < initial r),initial 0≤cap →
      ∀ (F:M→Target) (c:i₀→X) (e:Rad) (small:(e:ℝ)≤1) (μ:ℝ),
        0<μ → μ≤1 → ContMDiff IM 𝓘(ℝ,Target) ∞ F →
        let h:=installedQuarticAmplitude atlas B initial room pos
        let seed:=installedQuarticAmplitude_spec atlas B initial paid room pos
        let start:=PhysicalIterationState.first (n:=n) (M:=M) h seed.1 seed.2.1
        BlockEntrance (PhysicalIterationStandard atlas c e small B.block g F ((e:ℝ)*μ))
          PhysicalIterationState.amplitude (PhysicalIterationState.low atlas c e) 0
          (finiteExitCap atlas B initial room pos) room 0 start →
        NativeReferenceSecondThird atlas c e (1/2) F →
        (∀ i j,2≤j → j≤firstMeasuredFeedbackOrder B G 0 →
          ∀ y∈atlas.observationSet c e i,
          ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas c e F i)) y‖≤1/2) →
        OriginalFeedbackRefinement atlas B g F c e small μ L α room pos initial G := by
  obtain ⟨L,α,radius,hL,hα,hr,one,bookTail⟩:=prepaid_measured_analytic_refinement atlas unit g
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room pos within B increasing highObs G firstGrade
  let orders:=firstMeasuredFeedbackOrder B G
  have enough (r:ℕ):(B.block (r+1)).grade≤orders r:=by
    by_cases hr:r=0
    · subst r
      change (B.block 1).grade≤min G (quarticFeedbackOrder (B.block 1).grade (nativeGridFeedbackDepth n 0))
      exact le_min firstGrade (by dsimp only [quarticFeedbackOrder]; omega)
    · simp only [orders,firstMeasuredFeedbackOrder,ite_eq_right hr,quarticFeedbackOrder]; omega
  have limit (r:ℕ):orders r≤quarticFeedbackOrder (B.block (r+1)).grade (nativeGridFeedbackDepth n r):=by
    by_cases hr:r=0
    · subst r
      change min G (quarticFeedbackOrder (B.block 1).grade (nativeGridFeedbackDepth n 0)) ≤ _
      exact min_le_right _ _
    · simp only [orders,firstMeasuredFeedbackOrder,ite_eq_right hr,le_refl]
  have obs (r:ℕ) : CorrectionSourceObservation atlas (B.block r) (orders r) :=
    fun c e hs i z hz=>(highObs r c e hs i z hz).lower_grade (limit r)
  have lowObs (c:i₀→X) (e:Rad) (small:(e:ℝ)≤1) (r:ℕ) (i:i₀) (y:X)
      (hy:y∈atlas.observationSet c e i) := (obs r c e small i y hy).lower_grade (enough r)
  obtain ⟨oldCap,oldPos,metric,buy⟩:=bookTail room pos within B increasing lowObs
  obtain ⟨_,firstCap,_,firstPos,_,perturb⟩:=exists_physicalComparisonFirstArray_perturbation_cap
    atlas (B.block 0).grade (orders 0) (B.block 0).ε_pos pos.le
  refine ⟨min oldCap firstCap,lt_min oldPos firstPos,?_,?_⟩
  · intro c e hs family F μ hμ hμ1 r p st fee
    exact metric c e hs family F μ hμ hμ1 r p st (fee.trans (min_le_left _ _))
  intro initial paid entry F c e small μ hμ hμ1 smooth h seed start entrance low first
  have base : OriginalAnalyticRefinement atlas B g F c e small μ L α room pos initial :=
    buy initial paid (entry.trans (min_le_left _ _)) F c e small μ hμ hμ1 smooth entrance low (by
      intro i j hj limit y hy
      have w : (h^(B.block 0).ε)^(j-1)≤1 :=
        pow_le_one₀ (Real.rpow_nonneg seed.1.le _) (Real.rpow_le_one seed.1.le seed.2.1.le (B.block 0).ε_pos.le)
      exact (mul_le_of_le_one_left (norm_nonneg _) w).trans (first i j hj (limit.trans (enough 0)) y hy))
  obtain ⟨old,oldPaid,oldZero,oldHeight,oldTable,oldClass⟩:=base
  let original:=finiteExitCap atlas B initial room pos
  have originalPos (r:ℕ):0<original r:=(finiteExitCap_spec atlas B c e small initial paid room pos r).1
  have hspec:=physicalInitialAmplitude_spec atlas B.block original room pos originalPos
  have hFirst:h≤ initial 0 :=
    hspec.2.2.trans (((physicalUniformThreshold_spec atlas B.block original room pos originalPos 0).2.2.1).trans
      ((finiteExitCap_le_uniform atlas B initial room pos 0).trans (min_le_left _ _)))
  choose later laterPos laterBelow laterRows using fun k:ℕ=>exists_physicalComparisonFirstArray_cap
    atlas c e small F smooth (B.block (k+1)).grade (orders (k+1)) (B.block (k+1)).ε_pos pos.le
  let exitCap:=physicalUniformThreshold atlas B.block original room pos
  have exitPos (r:ℕ):0<exitCap r:=(physicalUniformThreshold_spec atlas B.block original room pos originalPos r).1
  let tail:ℕ→ℝ
    | 0 => old 0
    | k+1 => min (old (k+1)) (min (later k) (exitCap (k+1)))
  have below (r:ℕ):tail r≤old r:=by cases r with
    | zero => exact le_rfl
    | succ k => exact min_le_left _ _
  have fees (r:ℕ):0<tail r ∧ tail r ≤ initial r:=by
    refine ⟨?_,(below r).trans (oldPaid r).2⟩
    cases r with
    | zero => exact (oldPaid 0).1
    | succ k => exact lt_min (oldPaid (k+1)).1 (lt_min (laterPos k) (exitPos (k+1)))
  have unchanged:tail 0=initial 0:=oldZero
  refine ⟨tail,fees,unchanged,installedQuarticAmplitude_initial_congr atlas B tail initial room pos unchanged,?_,?_⟩
  · intro r amp u ha inside hu hu1 i j hj hJ y hy
    exact oldTable r amp u ha (inside.trans (finiteExitCap_mono atlas B tail old room pos below (r+1)))
      hu hu1 i j hj hJ y hy
  · intro r p st smallAmp atSlot lowPaid
    let N:=orders r
    let σ:=(e:ℝ)*μ
    let demand:=originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    have slot:p.amplitude≤tail r:=(atSlot.trans (finiteExitCap_le_uniform atlas B tail room pos r)).trans
      (min_le_left _ _)
    have atExit:p.amplitude≤exitCap r:=by
      cases r with
      | zero => exact smallAmp.trans hspec.2.2
      | succ k => exact slot.trans ((min_le_right _ _).trans (min_le_right _ _))
    have nativeCap:=atExit.trans (physicalUniformThreshold_native atlas B.block original room pos c e small r).2
    refine ⟨oldClass r p st smallAmp (atSlot.trans (finiteExitCap_mono atlas B tail old room pos below r)) lowPaid,?_⟩
    intro i y hy
    refine ⟨?_,?_⟩
    · intro j hj hJ
      cases r with
      | zero =>
        obtain ⟨_,_,_,test⟩:=perturb p.amplitude p.width p.positive
          ((smallAmp.trans hFirst).trans (entry.trans (min_le_right _ _))) p.width_pos p.width_le_one
        have atRef := first i j hj hJ y hy
        have w1: p.width*p.amplitude^(B.block 0).ε≤1 :=
          mul_le_one₀ p.width_le_one (Real.rpow_nonneg p.positive.le _) (Real.rpow_le_one p.positive.le p.small.le (B.block 0).ε_pos.le)
        have factor : (p.width*p.amplitude^(B.block 0).ε)^(j-1)≤1 := pow_le_one₀
          (mul_nonneg p.width_pos.le (Real.rpow_nonneg p.positive.le _)) w1
        have scaled := (mul_le_of_le_one_left (norm_nonneg _) factor).trans atRef
        exact (test c e small μ hμ.le hμ1 p.position p.smooth lowPaid).2 F smooth demand i j hj hJ y hy scaled
      | succ k =>
        exact laterRows k p.amplitude p.width p.positive (slot.trans ((min_le_right _ _).trans (min_le_left _ _)))
          p.width_pos p.width_le_one μ hμ.le hμ1 p.position p.smooth lowPaid demand j hj hJ i y hy
    · exact nativeComparisonDemand_high_jets atlas unit c e small (B.block r) N
        ((increasing r).trans (enough r)) g F p.position smooth p.smooth μ p.amplitude p.width room
        p.positive p.width_pos p.width_le_one pos.le nativeCap st.1 lowPaid i y hy (obs r c e small i y hy)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/- Independent check of the preferred atlas, the purchased exit observations
and the analytic consequence of actual first tables. Do not merge this branch. -/
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.AnalyticLemmas

open CriticalEmbedding.Reference Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 GlobalEmbedding.Offline
open Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "X" => CriticalEmbedding.E n
local notation "Rad" => {r : ℝ // 0<r}

theorem preferred_analytic_purchase (g : Draft.Metric n M) :
        ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
          (∀ i w,|atlas.cutoff i w| ≤ 1) ∧
          (∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M)) ∧
          ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
          ∀ room : ℝ,∀ pos : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
            ∃ B : PhysicalTransferBlocks atlas,QuarticBlockPrices B comparison velocity ∧
              ∃ cap>(0:ℝ),WeightMetricAllowance g atlas cap ∧
              ∀ (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q) (cb db : ℝ),
                analyticFirstTables B g h₇ height cb db →
                ∀ request : ℕ → ℝ,(∀ j,0<request j) →
                  let initial := weightInitialAllowance request cap
                  ∃ hp : ∀ j,0 < initial j,∀ bound>(0:ℝ),∃ (F : M → Target) (e : Rad) (μ : ℝ),
                    (e:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
                    analyticMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=initial) (hα:=hp)
                      (guard:=room) (hg:=pos) height cb db F e μ ∧
                    ∀ c : indices → X,∃ small : (e:ℝ)≤1,OriginalAnalyticRefinement atlas B g F c e small
                      μ L α room pos initial := by
  obtain ⟨indices,atlas,hA,charted⟩ := exists_preferred_unit_bufferedScalarAtlas (n:=n) (M:=M)
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩ := prepaid_analytic_first_table (n := n) (M := M) atlas hA g
  refine ⟨indices,atlas,hA,charted,L,α,radius,hL,hα,hr,one,?_⟩
  intro room pos within comparison velocity
  obtain ⟨block,prices,observations⟩ := exists_physicalBlockFamily atlas comparison velocity
  let B := physicalTransferBlocksOfExitFamily atlas block (fun r => (prices r).1) observations
  have priced : QuarticBlockPrices B comparison velocity := prices
  have monoGrade (j : ℕ) : (B.block j).grade≤(B.block (j+1)).grade := by
    rw [(priced j).1,(priced (j+1)).1]
    exact physicalOutputGrade_mono j
  obtain ⟨cap,pay,metric,install⟩ := buy room pos within B monoGrade observations
  exact ⟨B,priced,cap,pay,metric,install⟩

theorem firstTableStartAmplitude {k : ℕ} {t : Fin (k+1) → ℝ} {τ a : ℝ}
    (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : ∀ i, t i ∈ Ioc (0:ℝ) 1) (ha : 0 < a) :
    let x := min a 1 / 2
    x ∈ Ioo (0:ℝ) a ∧ x * Installation.FiniteStageMetricBudget.totalRatio τ t ∈ Ioc (0:ℝ) 1 := by
  intro x
  have hmin : 0 < min a (1:ℝ) := lt_min ha zero_lt_one
  have hx : 0 < x := half_pos hmin
  have small : x ≤ 1 := (half_lt_self hmin).le.trans (min_le_right _ _)
  have ratio : Installation.FiniteStageMetricBudget.totalRatio τ t ∈ Ioc (0:ℝ) 1 := by
    unfold Installation.FiniteStageMetricBudget.totalRatio
    exact ⟨mul_pos hτ.1 (Finset.prod_pos fun i _ => (ht i).1),
      (mul_le_of_le_one_right hτ.1.le
        (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans hτ.2⟩
  exact ⟨⟨hx,(half_lt_self hmin).trans_le (min_le_left _ _)⟩,mul_pos hx ratio.1,
    (mul_le_of_le_one_right hx.le ratio.2).trans small⟩

variable {g : Draft.Metric n M} {h₇ : 7≤n}
theorem firstTableTransportHeight {w₀ w₁ : M → CriticalEmbedding.E Q}
    {last : M → Target} {c₀ d₀ : ℝ} {steps₀ : ℕ} (same : w₀ = w₁)
    (installed : FiniteInstallationTo g w₀ (criticalHeightReadout n h₇) last c₀ d₀)
    (len : installed.K = steps₀+2) :
    ∃ I : FiniteInstallationTo g w₁ (criticalHeightReadout n h₇) last c₀ d₀, 2 ≤ I.K := by
  subst w₁
  exact ⟨installed, by rw [len]; exact Nat.le_add_left 2 steps₀⟩

theorem smooth_height_of_separating_scale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {height : M → V} {s : ℝ}
    (smooth : ContMDiff IM 𝓘(ℝ,V) ∞ (fun x => s • height x))
    (separates : Injective (fun x => s • height x)) :
    ContMDiff IM 𝓘(ℝ,V) ∞ height := by
  by_cases hs : s = 0
  · intro x
    have eq : height = fun _ : M => height x := by
      funext y
      exact congrArg height (show y = x from separates (by simp [hs]))
    rw [eq]
    exact (show ContMDiff IM 𝓘(ℝ,V) ∞ (fun _ : M => height x) from contMDiff_const) x
  · let L := s⁻¹ • ContinuousLinearMap.id ℝ V
    have back : L ∘ (fun x => s • height x) = height := by
      funext x
      change s⁻¹ • (s • height x) = height x
      rw [smul_smul,inv_mul_cancel₀ hs,one_smul]
    exact back ▸ (L.contMDiff.comp smooth)

theorem smooth_height_from_graph
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : ℕ} {height : M → CriticalEmbedding.E a} {s : ℝ}
    {dist : M → M → ℝ} {cb db : ℝ}
    (π₀ : Y →L[ℝ] CriticalEmbedding.E a) {F : M → Y}
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (margin : Draft.heightMargins (π₀ ∘ F) dist cb db)
    (read : π₀ ∘ F = fun x => s • height x) :
    ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E a) ∞ height := by
  apply smooth_height_of_separating_scale (s:=s)
  · rw [← read]
    exact π₀.contMDiff.comp smooth
  · rw [← read]
    exact CriticalEmbedding.Reference.injective_of_heightMargins margin

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.AnalyticLemmas

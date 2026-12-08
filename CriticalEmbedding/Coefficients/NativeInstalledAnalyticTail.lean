import CriticalEmbedding.Coefficients.NativeOriginalFirstTables

/-! The high and low analytic source class at the actual physical
reference. The first entrance, its radius and the incoming cap are
preserved when the later coefficient and reference prices are joined. -/

noncomputable section

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 GlobalEmbedding.Offline

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Amb" => ReferenceAmbient n
local notation "Target" => CriticalEmbedding.E (criticalDim n)

local notation "X" => CriticalEmbedding.E n
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
local notation "Rad" => {r : ℝ // 0<r}

/-- The geometric scale and F are named before the analytic tail
is refined. Both component prices are paid on exactly this reference. -/
def OriginalAnalyticRefinement {ι : Type*} [Fintype ι] (atlas : BufferedScalarAtlas ι n M)
    (B : PhysicalTransferBlocks atlas) (g : Draft.Metric n M) (F : M → Target) (c : ι → X)
    (e : Rad) (small : (e:ℝ)≤1) (μ L α room : ℝ) (pos : 0<room) (initial : ℕ → ℝ) : Prop :=
  let h := installedQuarticAmplitude atlas B initial room pos
  ∃ analytic : ℕ → ℝ,(∀ j,0<analytic j ∧ analytic j≤initial j) ∧ analytic 0=initial 0 ∧
    installedQuarticAmplitude atlas B analytic room pos=h ∧
    EndpointReferenceTable atlas B c e F analytic room pos ∧
    ∀ j (p : State),PhysicalIterationStandard atlas c e small B.block g F ((e:ℝ)*μ) j p →
      p.amplitude≤h → p.amplitude≤finiteExitCap atlas B analytic room pos j → ‖p.low atlas c e‖≤room →
      PhysicalAnalyticState atlas c e B.block g F μ L α room j p

/-- The original family is elected once. Its receipt can be applied to
any particular measured physical map and entrance without reselecting
a graph, parameter, scale or chart center. -/
theorem prepaid_measured_analytic_refinement {ι : Type*} [Fintype ι] (atlas : BufferedScalarAtlas ι n M)
    (hA : ∀ i w,|atlas.cutoff i w|≤1) (g : Draft.Metric n M) :
    ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
    ∀ room : ℝ,∀ pos : 0<room,room≤radius → ∀ (B : PhysicalTransferBlocks atlas),
      (∀ j,(B.block j).grade≤(B.block (j+1)).grade) →
      (∀ (c : ι → X) (e : Rad) (small : (e:ℝ)≤1) j i y,y∈atlas.observationSet c e i →
        ExitObservation (TransferAtlas.ofBufferedScalarAtlas atlas c e small) (B.block j)
          (B.block (j+1)).grade (atlas.nativeCharts c e i) y) →
      ∃ cap>(0:ℝ),WeightMetricAllowance g atlas cap ∧
      ∀ (initial : ℕ → ℝ) (paid : ∀ j,0<initial j),initial 0≤cap →
      ∀ (F : M → Target) (c : ι → X) (e : Rad) (small : (e:ℝ)≤1) (μ : ℝ),0<μ → μ≤1 →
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
  obtain ⟨L,α,radius,hL,hα,hr,h1,quote⟩ := exists_prepaid_physicalAnalyticClass atlas hA g (1/2)
  obtain ⟨mc,hm,_,metric,_⟩ := exists_prepaid_weight_geometry g atlas
  refine ⟨L,α,radius,hL,hα,hr,h1,?_⟩
  intro room pos within B graded observe
  obtain ⟨firstCap,firstPos,applyClass⟩ := quote room pos within (B.block 0) (B.block 1).grade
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
    apply sourceClass j p st _ low
    by_cases h : j=0
    · subst j
      rw [sourceZero]
      exact smallAmp
    · have paySource : joint j≤sourceCap j := by simpa [joint,h] using min_le_right (refCap j) (sourceCap j)
      exact entry.trans ((finiteExitCap_le_uniform atlas B joint room pos j).trans (min_le_min paySource le_rfl))

/-- This cap and the coefficient classes are selected before the
request, the graph and its absolute installation width. The actual
elected exit observations are retained for both the source and the
consecutive higher transfer block. -/
theorem prepaid_analytic_first_table {ι : Type*} [Fintype ι] (atlas : BufferedScalarAtlas ι n M)
    (hA : ∀ i w,|atlas.cutoff i w|≤1) (g : Draft.Metric n M) :
    ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
    ∀ room : ℝ,∀ pos : 0<room,room≤radius → ∀ (B : PhysicalTransferBlocks atlas),
      (∀ j,(B.block j).grade≤(B.block (j+1)).grade) →
      (∀ (c : ι → X) (e : Rad) (small : (e:ℝ)≤1) j i y,y∈atlas.observationSet c e i →
        ExitObservation (TransferAtlas.ofBufferedScalarAtlas atlas c e small) (B.block j)
          (B.block (j+1)).grade (atlas.nativeCharts c e i) y) →
      ∃ cap>(0:ℝ),WeightMetricAllowance g atlas cap ∧
        ∀ (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q) (cb db : ℝ),
          FirstTableBlockStarts B g h₇ height cb db →
          ∀ request : ℕ → ℝ,(∀ j,0<request j) →
            let initial := weightInitialAllowance request cap
            ∃ hp : ∀ j,0<initial j,∀ bound>(0:ℝ),∃ (F : M → Target) (e : Rad) (μ : ℝ),
              (e:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
              EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=initial) (hα:=hp)
                (guard:=room) (hg:=pos) height cb db F e μ ∧
              ∀ c : ι → X,∃ small : (e:ℝ)≤1,OriginalAnalyticRefinement atlas B g F c e small
                μ L α room pos initial := by
  obtain ⟨L,α,radius,hL,hα,hr,h1,quote⟩ := prepaid_measured_analytic_refinement atlas hA g
  refine ⟨L,α,radius,hL,hα,hr,h1,?_⟩
  intro room pos within B graded observe
  obtain ⟨cap,positive,metric,apply⟩ := quote room pos within B graded observe
  refine ⟨cap,positive,metric,?_⟩
  intro h₇ height cb db starts request requestPos initial
  obtain ⟨paid,elect⟩ := starts cap positive metric request requestPos room pos
  refine ⟨paid,?_⟩
  intro bound hb
  obtain ⟨F,e,μ,inside,μpos,μunit,metricStart,tables⟩ := elect bound hb
  refine ⟨F,e,μ,inside,μpos,μunit,metricStart,?_⟩
  intro c
  obtain ⟨small,_,entrance,_,_,_⟩ := metricStart.2.2.2.2 c
  exact ⟨small,apply initial paid (min_le_right _ _) F c e small μ μpos μunit metricStart.1
    entrance (tables c).1 (tables c).2⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

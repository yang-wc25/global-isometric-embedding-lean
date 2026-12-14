import CriticalEmbedding.Coefficients.NativeReferenceHeightReserve
import CriticalEmbedding.Coefficients.NativeFundedPolarChartCover
import CriticalEmbedding.Coefficients.NativeElectedRespondingGraph
import CriticalEmbedding.Coefficients.NativeInstalledAnalyticTail
import CriticalEmbedding.Coefficients.NativeOriginalFirstTables
import CriticalEmbedding.Coefficients.NativeBufferedGaussianHistory
import CriticalEmbedding.Reference.C1Realization

/-! The true compact-source buffered atlas, elected physical quartic
blocks and fully priced first two grades of the selected original
embedded graph. -/

noncomputable section
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology NNReal Bundle Manifold

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing
  Installation Correction.Phase1 GlobalEmbedding.Offline

attribute [local instance 2100] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Amb" => ReferenceAmbient n
local notation "Target" => CriticalEmbedding.E (criticalDim n)

local notation "Rad" => {r : ℝ // 0 < r}

/-- The initial metric entrance and the two tables used to refine the
analytic tail are read from the same installed map at the same width.
All observation prices and the cap precede that installation. -/
private theorem prepaid_original_quartic_blocks
    {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i w,|atlas.cutoff i w|≤1) (g : Draft.Metric n M) :
    ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
    ∀ room : ℝ,∀ pos : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ B : PhysicalTransferBlocks atlas,QuarticBlockPrices B comparison velocity ∧
        ∃ cap>(0:ℝ),WeightMetricAllowance g atlas cap ∧
        ∀ (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q) (cb db : ℝ),
          FirstTableBlockStarts B g h₇ height cb db →
          ∀ request : ℕ → ℝ,(∀ j,0<request j) →
            let initial := weightInitialAllowance request cap
            ∃ hp : ∀ j,0 < initial j,∀ bound>(0:ℝ),∃ (F : M → Target) (e : Rad) (μ : ℝ),
              (e:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
              EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=initial) (hα:=hp)
                (guard:=room) (hg:=pos) height cb db F e μ ∧
              ∀ c : «ι» → CriticalEmbedding.E n,∃ small : (e:ℝ)≤1,
                OriginalAnalyticRefinement atlas B g F c e small μ L α room pos initial := by
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩ := prepaid_measured_analytic_refinement atlas hA g
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room pos within comparison velocity
  obtain ⟨block,prices,observations⟩ := exists_physicalBlockFamily atlas comparison velocity
  let B := physicalTransferBlocksOfExitFamily atlas block (fun r => (prices r).1) observations
  have priced : QuarticBlockPrices B comparison velocity := prices
  have monoGrade (j : ℕ) : (B.block j).grade≤(B.block (j+1)).grade := by
    rw [(priced j).1,(priced (j+1)).1]
    exact physicalOutputGrade_mono j
  obtain ⟨cap,pay,metric,refineTail⟩ := buy room pos within B monoGrade observations
  refine ⟨B,priced,cap,pay,metric,?_⟩
  intro h₇ height cb db starts request requestPos initial
  obtain ⟨paid,elect⟩ := starts cap pay metric request requestPos room pos
  refine ⟨paid,?_⟩
  intro bound hb
  obtain ⟨F,e,μ,inside,μpos,μunit,metricStart,tables⟩ := elect bound hb
  refine ⟨F,e,μ,inside,μpos,μunit,metricStart,?_⟩
  intro c
  obtain ⟨small,_,entrance,_,_,_⟩ := metricStart.2.2.2.2 c
  exact ⟨small,refineTail initial paid (min_le_right _ _) F c e small μ μpos μunit metricStart.1
    entrance (tables c).1 (tables c).2⟩

/-- The original metric chooses the finite cutoffs and the uniform
comparison class before the reference is supplied. Each price menu
then supplies genuine exit observations at every possible origin.
The analytic tail is computed on the very map entering block zero. -/
theorem original_metric_analytic_starts
    (hn : max originalFourThreshold physicalSchurThreshold≤n)
    (g : Draft.Metric n M) (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
          (∀ i w,|atlas.cutoff i w|≤1) ∧
          ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
          ∀ room : ℝ,∀ pos : 0 < room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
            ∃ B : PhysicalTransferBlocks atlas,QuarticBlockPrices B comparison velocity ∧
              ∃ cap>(0:ℝ),WeightMetricAllowance g atlas cap ∧
              ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
              ∀ request : ℕ → ℝ,(∀ j,0<request j) →
                let initial := weightInitialAllowance request cap
                ∃ hp : ∀ j,0 < initial j,∀ bound>(0:ℝ),∃ (F : M → Target) (e : Rad) (μ : ℝ),
                  (e:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
                  EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=initial) (hα:=hp)
                    (guard:=room) (hg:=pos) (fun x => s • height x) cb db F e μ ∧
                  ∀ c : indices → CriticalEmbedding.E n,∃ small : (e:ℝ)≤1,
                    OriginalAnalyticRefinement atlas B g F c e small μ L α room pos initial := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,hb,embed,s,hs,g₀,cb,db,reserve,half,margin,choose⟩ := original_metric_first_tables hn g U hU Nmin
  obtain ⟨indices,atlas,hA⟩ := exists_unit_bufferedScalarAtlas (n:=n) (M:=M)
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩ := prepaid_original_quartic_blocks atlas hA g
  refine ⟨b₀,hb,embed,s,hs,g₀,cb,db,reserve,half,margin,indices,atlas,hA,L,α,radius,hL,hα,hr,one,?_⟩
  intro room pos within comparison velocity
  obtain ⟨B,priced,cap,pay,metric,install⟩ := buy room pos within comparison velocity
  refine ⟨B,priced,cap,pay,metric,?_⟩
  intro f gram contract
  let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
  have starts : FirstTableBlockStarts B g h₇ (fun x => s • height x) cb db :=
    choose f gram contract (atlas:=atlas) B
  exact install h₇ (fun x => s • height x) cb db starts

/-- The installed analytic atlas is selected from the same preferred
charts used by the original cutoff price menu. The chart identity is
retained with this very atlas throughout the block family. -/
theorem original_metric_analytic_starts_preferred
    (hn : max originalFourThreshold physicalSchurThreshold≤n)
    (g : Draft.Metric n M) (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
          (∀ i w,|atlas.cutoff i w|≤1) ∧
          (∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M)) ∧
          ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
          ∀ room : ℝ,∀ pos : 0 < room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
            ∃ B : PhysicalTransferBlocks atlas,QuarticBlockPrices B comparison velocity ∧
              ∃ cap>(0:ℝ),WeightMetricAllowance g atlas cap ∧
              ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
              ∀ request : ℕ → ℝ,(∀ j,0<request j) →
                let initial := weightInitialAllowance request cap
                ∃ hp : ∀ j,0 < initial j,∀ bound>(0:ℝ),∃ (F : M → Target) (e : Rad) (μ : ℝ),
                  (e:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
                  EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=initial) (hα:=hp)
                    (guard:=room) (hg:=pos) (fun x => s • height x) cb db F e μ ∧
                  ∀ c : indices → CriticalEmbedding.E n,∃ small : (e:ℝ)≤1,
                    OriginalAnalyticRefinement atlas B g F c e small μ L α room pos initial := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,hb,embed,s,hs,g₀,cb,db,reserve,half,margin,choose⟩ := original_metric_first_tables hn g U hU Nmin
  obtain ⟨indices,atlas,hA,charted⟩ := exists_preferred_unit_bufferedScalarAtlas (n:=n) (M:=M)
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩ := prepaid_original_quartic_blocks atlas hA g
  refine ⟨b₀,hb,embed,s,hs,g₀,cb,db,reserve,half,margin,indices,atlas,hA,charted,L,α,radius,hL,hα,hr,one,?_⟩
  intro room pos within comparison velocity
  obtain ⟨B,priced,cap,pay,metric,install⟩ := buy room pos within comparison velocity
  refine ⟨B,priced,cap,pay,metric,?_⟩
  intro f gram contract
  let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
  have starts : FirstTableBlockStarts B g h₇ (fun x => s • height x) cb db :=
    choose f gram contract (atlas:=atlas) B
  exact install h₇ (fun x => s • height x) cb db starts

/-- Fix the actual C¹ realization, its smooth approximation and the
preferred physical atlas before the neighbourhood and frequency bounds.
For each request, the original graph, the buffered program and the
initial tables for every block family all use this reference. -/
theorem original_metric_uniform_preferred_buffered_starts
    (hn : max originalFourThreshold physicalSchurThreshold≤n)
    (g : Draft.Metric n M) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∃ f : M → Amb,Draft.c1Realizes g₀ f ∧ Draft.approximationContract g₀ f ∧
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
              (∀ i w,|atlas.cutoff i w|≤1) ∧
              (∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M)) ∧
              ∀ U : M → Set M,(∀ x,U x∈𝓝 x) → ∀ Nmin : Fin 2 → ℕ,
                RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
                BufferedGaussianMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
                ∀ B : PhysicalTransferBlocks atlas,FirstTableBlockStarts B g h₇ (fun x => s • height x) cb db := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,buy⟩ := original_metric_uniform_buffered_reference_starts hn g
  have hn₃ : 3≤n := (show 3≤7 by decide).trans h₇
  obtain ⟨f,realizes,approximation⟩ := Reference.exists_c1_reference hn₃ g₀
  obtain ⟨refF,a,positive,small,smoothRef,immRef,close,der,serve⟩ := buy f realizes approximation
  obtain ⟨indices,atlas,cutoffs,charted⟩ := exists_preferred_unit_bufferedScalarAtlas (n:=n) (M:=M)
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,approximation,refF,a,positive,small,smoothRef,immRef,
    close,der,indices,atlas,cutoffs,charted,?_⟩
  intro U hU Nmin
  obtain ⟨responding,buffered⟩ := serve U hU Nmin
  refine ⟨responding,buffered,?_⟩
  intro B
  exact BufferedGaussianMaterialData.first_table_starts buffered hh smoothRef rfl B

#print axioms original_metric_uniform_preferred_buffered_starts

/-- The compact manifold supplies a single C¹ realization of the reserved
metric and its approximation contract. All block families and initial requests use
this same realization and the same height chosen for the original metric. -/
theorem original_metric_analytic_starts_of_horizontalStart
    (hn : max originalFourThreshold physicalSchurThreshold≤n)
    (g : Draft.Metric n M) (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∃ f : M → Amb, Draft.c1Realizes g₀ f ∧ Draft.approximationContract g₀ f ∧
        ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
          (∀ i w,|atlas.cutoff i w|≤1) ∧
          (∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M)) ∧
          ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
          ∀ room : ℝ,∀ pos : 0 < room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
            ∃ B : PhysicalTransferBlocks atlas,QuarticBlockPrices B comparison velocity ∧
              ∃ cap>(0:ℝ),WeightMetricAllowance g atlas cap ∧
              ∀ request : ℕ → ℝ,(∀ j,0<request j) →
                let initial := weightInitialAllowance request cap
                ∃ hp : ∀ j,0 < initial j,∀ bound>(0:ℝ),∃ (F : M → Target) (e : Rad) (μ : ℝ),
                  (e:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
                  EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=initial) (hα:=hp)
                    (guard:=room) (hg:=pos) (fun x => s • height x) cb db F e μ ∧
                  ∀ c : indices → CriticalEmbedding.E n,∃ small : (e:ℝ)≤1,
                    OriginalAnalyticRefinement atlas B g F c e small μ L α room pos initial := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,hb,embed,_,_,_,_,s,hs,g₀,cb,db,reserve,half,margin,_,_,f,gram,approximation,
    _,_,_,_,_,_,_,_,indices,atlas,cutoffs,charted,serve⟩ :=
    original_metric_uniform_preferred_buffered_starts hn g
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩ := prepaid_original_quartic_blocks atlas cutoffs g
  refine ⟨b₀,hb,embed,s,hs,g₀,cb,db,reserve,half,margin,f,gram,approximation,
    indices,atlas,cutoffs,charted,L,α,radius,hL,hα,hr,one,?_⟩
  intro room pos within comparison velocity
  obtain ⟨B,priced,cap,pay,metric,install⟩ := buy room pos within comparison velocity
  let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
  have starts := (serve U hU Nmin).2.2 B
  exact ⟨B,priced,cap,pay,metric,install h₇ (fun x => s • height x) cb db starts⟩

#print axioms original_metric_analytic_starts
#print axioms original_metric_analytic_starts_preferred
#print axioms original_metric_analytic_starts_of_horizontalStart


/-- Preserve the actual smooth reference and the buffered Gaussian
program before any physical atlas or terminal width is requested.
The height, reserve metric and horizontal approximation all come from
one invocation of the original prescribed-metric response. -/
theorem original_metric_buffered_reference_starts
    (hn : max originalFourThreshold physicalSchurThreshold≤n)
    (g : Draft.Metric n M) (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
            BufferedGaussianMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readout,graph,serve⟩ := original_metric_uniform_buffered_reference_starts hn g
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readout,graph,?_⟩
  intro f exactGram approximation
  obtain ⟨refF,a,positive,small,smoothRef,immRef,close,der,both⟩ :=
    serve f exactGram approximation
  exact ⟨refF,a,positive,small,smoothRef,immRef,close,der,both U hU Nmin⟩

/-- Choose the preferred physical atlas after the smooth reference has
been fixed and before any subsequent price or scale. Both the original
response and its buffered Gaussian program use that same reference,
height and reserve metric. -/
theorem original_metric_preferred_buffered_starts
    (hn : max originalFourThreshold physicalSchurThreshold≤n)
    (g : Draft.Metric n M) (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
              (∀ i w,|atlas.cutoff i w|≤1) ∧
              (∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M)) ∧
              RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
              BufferedGaussianMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,buy⟩ := original_metric_buffered_reference_starts hn g U hU Nmin
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,?_⟩
  intro f exactGram approximation
  obtain ⟨refF,a,positive,small,smoothRef,immRef,«near»,der,responding,buffered⟩ :=
    buy f exactGram approximation
  obtain ⟨indices,atlas,cutoffs,charted⟩ := exists_preferred_unit_bufferedScalarAtlas (n:=n) (M:=M)
  exact ⟨refF,a,positive,small,smoothRef,immRef,«near»,der,indices,atlas,cutoffs,charted,
    responding,buffered⟩

/-- The unconditional compact-manifold realization supplies the reserve
metric input to the strong buffered construction. The C¹ realization
and the smooth reference are retained as distinct, fixed maps. -/
theorem original_metric_preferred_buffered_starts_of_horizontalStart
    (hn : max originalFourThreshold physicalSchurThreshold≤n)
    (g : Draft.Metric n M) (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∃ f : M → Amb,Draft.c1Realizes g₀ f ∧ Draft.approximationContract g₀ f ∧
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
              (∀ i w,|atlas.cutoff i w|≤1) ∧
              (∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M)) ∧
              RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
              BufferedGaussianMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,approximation,refF,a,positive,small,smoothRef,immRef,
    close,der,indices,atlas,cutoffs,charted,serve⟩ := original_metric_uniform_preferred_buffered_starts hn g
  obtain ⟨responding,buffered,_⟩ := serve U hU Nmin
  exact ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,approximation,refF,a,positive,small,smoothRef,immRef,
    close,der,indices,atlas,cutoffs,charted,responding,buffered⟩

#print axioms original_metric_buffered_reference_starts
#print axioms original_metric_preferred_buffered_starts
#print axioms original_metric_preferred_buffered_starts_of_horizontalStart

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

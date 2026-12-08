import CriticalEmbedding.Coefficients.NativeQuarticReferenceStart

/-! The attained reference supplies the genuine smoothed comparison
and current ellipticity at every input accepted by the physical
quartic correction, at its previously elected radius and amplitude. -/

noncomputable section

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference Endpoint Convergence Convergence.Smoothing

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Amb" => ReferenceAmbient n
local notation "Target" => CriticalEmbedding.E (criticalDim n)

/-- One cap and one absolute low-jet guard apply throughout all
later analytic refinements. All the observations refer to the
particular initial map and scale returned in this receipt. -/
def ComparedBlockStarts {ι : Type*} [Fintype ι] {atlas : BufferedScalarAtlas ι n M}
    (B : PhysicalTransferBlocks atlas) (g : Draft.Metric n M) (h : 7≤n)
    (height : M → CriticalEmbedding.E Q) (cb db cap L α radius : ℝ) : Prop :=
  ∀ request : ℕ → ℝ,(∀ j,0<request j) → ∀ room : ℝ,∀ positive : 0<room,room≤radius →
    let initial := weightInitialAllowance request cap
    ∃ hp : ∀ j,0<initial j,∀ bound>(0:ℝ),∃ (F : M → Target) (r : {s : ℝ // 0<s}) (μ : ℝ),
      (r:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
      EmbeddedMetricStart (g:=g) (h₇:=h) (blocks:=B) (analytic:=initial) (hα:=hp)
        (guard:=room) (hg:=positive) height cb db F r μ ∧
      ∀ c : ι → CriticalEmbedding.E n,NativeReferenceSecondThird atlas c r (1/2) F ∧
        ∃ hr : (r:ℝ)≤1,∀ analytic : ℕ → ℝ,(∀ j,analytic j≤initial j) →
          InstalledWeightJetReader atlas B c r hr g F μ L α analytic room positive

theorem ReferencedBlockStarts.comparison_readers {ι : Type*} [Fintype ι]
    {atlas : BufferedScalarAtlas ι n M} {B : PhysicalTransferBlocks atlas} {g : Draft.Metric n M}
    {h : 7≤n} {height : M → CriticalEmbedding.E Q} {cb db cap L α radius : ℝ}
    (starts : ReferencedBlockStarts B g h height cb db) (hc : 0<cap)
    (metric : WeightMetricAllowance g atlas cap)
    (guard : UniformPhysicalComparisonLowJets g atlas (1/2) L α radius) :
    ComparedBlockStarts B g h height cb db cap L α radius := by
  intro request hp room pos inside initial
  obtain ⟨positive,elect⟩ := starts cap hc metric request hp room pos
  refine ⟨positive,?_⟩
  intro bound paid
  obtain ⟨F,r,μ,le,hμ,unit,first,source⟩ := elect bound paid
  refine ⟨F,r,μ,le,hμ,unit,first,?_⟩
  intro c
  obtain ⟨hr,_,_,elliptic,_,_⟩ := first.2.2.2.2 c
  refine ⟨source c,hr,?_⟩
  intro analytic smaller stage p standard entry low
  have small : finiteExitCap atlas B analytic room pos stage≤cap :=
    (finiteExitCap_le_uniform atlas B analytic room pos stage).trans
      ((min_le_left _ _).trans ((smaller stage).trans (min_le_right _ _)))
  exact incoming_immersed_weight_jets_of_state metric guard B c r hr F first.1 elliptic (source c)
    μ hμ unit analytic room pos inside stage p standard entry small low

/-- Select the metric threshold and all three comparison constants
before the price arrays, the actual block family, the request and
the horizontal response. -/
theorem prepaid_reference_comparison {ι : Type*} [Fintype ι] (atlas : BufferedScalarAtlas ι n M)
    (g : Draft.Metric n M) :
    ∃ cap>(0:ℝ),cap≤1/2 ∧ WeightMetricAllowance g atlas cap ∧
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ (B : PhysicalTransferBlocks atlas) (h : 7≤n) (height : M → CriticalEmbedding.E Q) (cb db : ℝ),
        ReferencedBlockStarts B g h height cb db → ComparedBlockStarts B g h height cb db cap L α radius := by
  obtain ⟨cap,pos,half,metric,buy⟩ := exists_prepaid_weight_geometry g atlas
  obtain ⟨L,α,radius,hl,ha,hr,one,guard⟩ := buy (1/2)
  exact ⟨cap,pos,half,metric,L,α,radius,hl,ha,hr,one,
    fun _ _ _ _ _ source => source.comparison_readers pos metric guard⟩

/-- A single price class for each original buffered atlas pays the
physical incoming comparison arrays of every later acquired first
block, including all sufficiently small real material radii. -/
theorem original_metric_attained_comparison
    (hn : max originalFourThreshold physicalSchurThreshold≤n)
    (g : Draft.Metric n M) (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∀ {ι : Type*} [Fintype ι] (atlas : BufferedScalarAtlas ι n M),
          ∃ cap>(0:ℝ),cap≤1/2 ∧ WeightMetricAllowance g atlas cap ∧
            ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
            ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
            ∀ comparison velocity : ℕ → ℝ≥0,
              (∀ blocks : PhysicalTransferBlocks atlas,QuarticBlockPrices blocks comparison velocity →
                ComparedBlockStarts blocks g h₇ (fun x => s • height x) cb db cap L α radius) ∧
              ∃ blocks : PhysicalTransferBlocks atlas,QuarticBlockPrices blocks comparison velocity ∧
                ComparedBlockStarts blocks g h₇ (fun x => s • height x) cb db cap L α radius := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,hb,embed,s,hs,g₀,cb,db,reserve,half,margin,select⟩ :=
    original_metric_quartic_reference_starts hn g U hU Nmin
  refine ⟨b₀,hb,embed,s,hs,g₀,cb,db,reserve,half,margin,?_⟩
  intro ι inst atlas
  obtain ⟨cap,pos,small,metric,L,α,radius,hL,hα,hr,unit,buy⟩ := prepaid_reference_comparison atlas g
  refine ⟨cap,pos,small,metric,L,α,radius,hL,hα,hr,unit,?_⟩
  intro f gram contract comparison velocity
  obtain ⟨every,blocks,priced,source⟩ := select f gram contract atlas comparison velocity
  exact ⟨fun B pay => buy B h₇ _ cb db (every B pay),blocks,priced,buy blocks h₇ _ cb db source⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

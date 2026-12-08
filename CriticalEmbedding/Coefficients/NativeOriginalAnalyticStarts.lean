import CriticalEmbedding.Coefficients.NativeInstalledAnalyticTail

/-! The true compact-source buffered atlas, elected physical quartic
blocks and fully priced first two grades of the selected original
embedded graph. -/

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
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
          (∀ i w,|atlas.cutoff i w|≤1) ∧
          ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
          ∀ room : ℝ,∀ pos : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
            ∃ B : PhysicalTransferBlocks atlas,QuarticBlockPrices B comparison velocity ∧
              ∃ cap>(0:ℝ),WeightMetricAllowance g atlas cap ∧
              ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
              ∀ request : ℕ → ℝ,(∀ j,0<request j) →
                let initial := weightInitialAllowance request cap
                ∃ hp : ∀ j,0<initial j,∀ bound>(0:ℝ),∃ (F : M → Target) (e : Rad) (μ : ℝ),
                  (e:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
                  EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=initial) (hα:=hp)
                    (guard:=room) (hg:=pos) (fun x => s • height x) cb db F e μ ∧
                  ∀ c : indices → X,∃ small : (e:ℝ)≤1,
                    OriginalAnalyticRefinement atlas B g F c e small μ L α room pos initial := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,hb,embed,s,hs,g₀,cb,db,reserve,half,margin,choose⟩ := original_metric_first_tables hn g U hU Nmin
  obtain ⟨indices,atlas,hA⟩ := exists_unit_bufferedScalarAtlas (n:=n) (M:=M)
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩ := prepaid_analytic_first_table atlas hA g
  refine ⟨b₀,hb,embed,s,hs,g₀,cb,db,reserve,half,margin,indices,atlas,hA,L,α,radius,hL,hα,hr,one,?_⟩
  intro room pos within comparison velocity
  obtain ⟨block,prices,observations⟩ := exists_physicalBlockFamily atlas comparison velocity
  let B := physicalTransferBlocksOfExitFamily atlas block (fun r => (prices r).1) observations
  have priced : QuarticBlockPrices B comparison velocity := prices
  have monoGrade (j : ℕ) : (B.block j).grade≤(B.block (j+1)).grade := by
    rw [(priced j).1,(priced (j+1)).1]
    exact physicalOutputGrade_mono j
  obtain ⟨cap,pay,metric,install⟩ := buy room pos within B monoGrade observations
  refine ⟨B,priced,cap,pay,metric,?_⟩
  intro f gram contract
  exact install h₇ _ cb db (choose f gram contract (atlas:=atlas) B)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

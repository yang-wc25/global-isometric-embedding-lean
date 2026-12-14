import CriticalEmbedding.Feedback.ExecutedDemandDecay
import CriticalEmbedding.Endpoint.QuarticWeightEndpoint

/-!
# Demand along positive stages of the recorded execution

A positive stage always has a real incoming edge, including the first
advance and any subsequent repeats. Read the complete smoothing window
at that edge. Keep the exact record so this applies unmodified both to
a prescribed first edge and to a four-weight execution.
-/

noncomputable section
open Set Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation Correction.Phase1

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

variable {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget β : ℕ → ℝ}
  {comparison velocity : ℕ → ℝ≥0}

theorem executed_input_after_first
    (cut : ∀ i y, |ag.cutoff i y| ≤ 1)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (observe : ∀ t i z, z ∈ ag.observationSet c s i →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block t)
        (blocks.block (t+1)).grade (ag.nativeCharts c s i) z)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (h : Pos) (small : (h:ℝ) < 1)
    (positive : ∀ t, 0 ≤ β t) (fine : ∀ t, 2*β t ≤ blockExponent t/4096)
    (record : ℕ → State → State → Prop) :
    let cap := finiteExitCap ag blocks budget guard hg
    let σ := (s:ℝ)*μ
    let start : State := PhysicalIterationState.first (h:ℝ) h.2 small
    let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β cap guard
    ∀ r, 0 < r → ∀ p, sys.Reached record start r p → p.amplitude ≤ cap r →
    ∃ (t : ℕ) (q : State), (r = t ∨ (r = t+1 ∧ sys.residual t p ≤ 1 ∧ sys.placement t p ≤ 1)) ∧
      sys.Reached record start t q ∧
      PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β cap guard t q p ∧
      record t q p ∧
      ∀ (P : PhysicalFeedbackParameters n r) {κ : Type*} [DecidableEq κ]
        (windows : FeedbackMaterialWindows ag κ)
        (J : ℕ) (tol : Pos), p.amplitude ≤ (executedDemandEntry ag r J tol:ℝ) →
        let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r P p windows
        ∀ d : Pos, (d:ℝ) ≤ p.width*p.amplitude^(blocks.block r).ε →
        ∀ i, ForcingJet J d (site.chart i).target (site.obs i)
          (chartTensorField (site.chart i) site.demand.val) ((tol:ℝ)*p.amplitude^(1/32:ℝ)) := by
  intro cap σ start sys r stagePos p reached entry
  have predecessor : ∃ (t : ℕ) (q : State),
      (r = t ∨ (r = t+1 ∧ sys.residual t p ≤ 1 ∧ sys.placement t p ≤ 1)) ∧
      sys.Reached record start t q ∧
      PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β cap guard t q p ∧ record t q p := by
    cases reached with
    | initial => exact (Nat.lt_irrefl _ stagePos).elim
    | @step t q p past op actual => exact ⟨t,q,Or.inl rfl,past,op,actual⟩
    | @exit t q p past op actual residual placement =>
      exact ⟨t,q,Or.inr ⟨rfl,residual,placement⟩,past,op,actual⟩
  obtain ⟨t,q,index,past,step,actual⟩ := predecessor
  refine ⟨t,q,index,past,step,actual,?_⟩
  intro P κ inst windows J tol under
  exact PhysicalFiniteStep.executed_demand_through_buffer (r:=r) (budget:=budget)
    (hg:=hg) cut prices (observe t) smooth hμ hμ₁ (positive t) (fine t)
      step entry P windows J tol under

end CriticalEmbedding.Endpoint
end

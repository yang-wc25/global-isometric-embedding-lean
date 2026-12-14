import CriticalEmbedding.Feedback.HistoryFineReturnLedger

/-! # Install the two return increases without changing the physical stages

The cubic source is quoted after the quadratic return is paid. The
fourth source sees both increases. Transfer the earlier solves, not
only their existence, to this final book and keep their exact fields
in the feedback components.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Module.Basis (Fin n) ℝ (E n))
  (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
  (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
local notation "depthₛ" => (nativeGridFeedbackDepth n r)
local notation "ratesₛ" => (fun t : Fin 3 ↦ (raw t).buffered)
local notation "cutsₛ" => (nativeGridCountRate «ι» n)
local notation:max "pricesₛ" K:arg => (NativeGridSeedCosts.physicalAtlasPrices K atlas win.window win.closed win.inside r m)
local notation:max "bookₛ" K:arg => (prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis m depthₛ ratesₛ (pricesₛ K) cutsₛ)
local notation:max "parₛ" K:arg => (pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j β basis atlas win r m raw K)

theorem history_fine_return_tables (second third : ℝ≥0) :
    let middle := historyFineReturnBook cost 0 second
    let last := historyFineReturnBook middle 1 third
    parₛ middle = parₛ cost ∧ parₛ last = parₛ cost ∧
    (bookₛ middle).2 0 = (bookₛ cost).2 0 ∧
    (bookₛ last).2 0 = (bookₛ cost).2 0 ∧
    (bookₛ last).2 1 = (bookₛ middle).2 1 ∧
    (bookₛ middle).1 0 = (bookₛ cost).1 0 ∧
    (bookₛ last).1 1 = (bookₛ middle).1 1 ∧
    (∀ i, (last.mean i).loss = (cost.mean i).loss) ∧
    (∀ i, ((bookₛ last).1 i).loss = ((bookₛ cost).1 i).loss ∧
      ((bookₛ last).2 i).loss = ((bookₛ cost).2 i).loss) := by
  intro middle last
  have first := history_fine_return_parameters (q:=q) j β basis atlas win r m raw cost 0 second
  have next := history_fine_return_parameters (q:=q) j β basis atlas win r m raw middle 1 third
  have h₀ := first.2.1 0 (by decide)
  have hm (i : Fin 2) : (last.mean i).loss = (cost.mean i).loss :=
    (next.2.2.2.2 i).1.trans (first.2.2.2.2 i).1
  refine ⟨first.1,next.1.trans first.1,h₀,(next.2.1 0 (by decide)).trans h₀,
    next.2.1 1 (by decide),first.2.2.1,next.2.2.1,hm,?_⟩
  exact Coefficients.FlagStarRows.SmallPaths.original_prepaid_grid_book_losses
    (Key₁:=ℕ⊕ℕ) (Atlas₁:=«ι») (codim₁:=q) (Manifold₁:=M)
    j β basis m depthₛ ratesₛ ratesₛ (pricesₛ last) (pricesₛ cost) cutsₛ cutsₛ
    (fun _ => rfl) rfl rfl hm

#print axioms history_fine_return_tables

variable {C₂ C₃ C₄ : Type*} [Fintype C₂] [Fintype C₃] [Fintype C₄]
  (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M) (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
  (second third : ℝ≥0)
local notation "middleₛ" => historyFineReturnBook cost 0 second
local notation "lastₛ" => historyFineReturnBook middleₛ 1 third
local notation "live" => site.withMaterialPhases phase wave

theorem history_fine_return_components
    (primary : PrimaryFeedbackComponents (live) m 1 1)
    (two : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw cost
      primary.selected primary.selected primary.selected 0 C₂)
    (three : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw middleₛ
      primary.selected two.output primary.selected 1 C₃)
    (four : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw lastₛ
      primary.selected two.output three.output 2 C₄) :
    ∃ parts : FeedbackComponentWeights (live) m (fun _ ↦ 5) (fun _ ↦ 5),
      parts.weights = ![primary.selected.weight,two.output.weight,three.output.weight,four.output.weight] := by
  let B := historyFineReturnStage j β basis r m raw cost site phase wave 0 second two
  let B' := historyFineReturnStage j β basis r m raw middleₛ site phase wave 1 third B
  let C := historyFineReturnStage j β basis r m raw middleₛ site phase wave 1 third three
  exact feedbackComponents_of_split_stages j β basis site phase wave r m raw lastₛ primary B' C four

#print axioms history_fine_return_components

end CriticalEmbedding.Convergence.RegisteredGridSpectrum

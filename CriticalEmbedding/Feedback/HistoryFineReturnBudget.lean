import CriticalEmbedding.Convergence.Smoothing.FixedMomentParameterOrder

/-! # Buy the harmonic contribution before drawing the grid

At the full order the mixed rate in the actual return is the very rate
used in the book. The only extra coefficient is the chart tariff times
the harmonic bill. It is bought at the outgoing stage without changing
the exponents or charging any earlier table.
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

def historyFineReturnBook (K : NativeGridSeedCosts) (t : Fin 2) (extra : ℝ≥0) : NativeGridSeedCosts :=
  {K with mean := fun a => if a = t then
    ⟨(K.mean a).coefficient + extra, (K.mean a).loss⟩ else K.mean a}

private theorem rate_eq {a b : ForcingSeedRate}
    (c : a.coefficient = b.coefficient) (l : a.loss = b.loss) : a = b := by
  cases a
  cases b
  congr <;> assumption

theorem history_fine_return_price (mean primary cuts word count rate : ForcingSeedRate)
    (chart : ℝ≥0) (degree : ℕ)
    (loss : (count.times rate).loss ≤ max mean.loss (mixedActiveSeedRate degree primary cuts word).loss) :
    let harmonic := count.times rate
    let mixed := mixedActiveSeedRate degree primary cuts word
    let tariff := ForcingSeedRate.fixed chart
    let raised : ForcingSeedRate := ⟨mean.coefficient + chart*harmonic.coefficient,mean.loss⟩
    mean.plus (tariff.times (harmonic.plus mixed)) =
      raised.plus (mixedActiveSeedRate degree primary cuts (tariff.times word)) := by
  intro harmonic mixed tariff raised
  apply rate_eq
  · change mean.coefficient + chart*(harmonic.coefficient + cuts.coefficient*
        (1+2*primary.coefficient)^degree*word.coefficient) =
      (mean.coefficient+chart*harmonic.coefficient) +
        cuts.coefficient*(1+2*primary.coefficient)^degree*(chart*word.coefficient)
    ring
  · let head := cuts.loss + (degree:ℝ≥0)*primary.loss
    change max mean.loss (0 + max harmonic.loss (head + word.loss)) =
      max mean.loss (head + (0 + word.loss))
    rw [zero_add,zero_add]
    exact le_antisymm
      (max_le (le_max_left _ _) (max_le loss (le_max_right _ _)))
      (max_le_max_left _ (le_max_right _ _))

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

/-- Perform the finite index calculation before instantiating any atlas
coefficient or inverse. In particular the unused future columns never
need to be unfolded. -/
private theorem history_prior_rates
    (N : Fin 3 → ℕ) (T : Fin 3 → ℝ≥0) (mask : Fin 3 → ForcingSeedRate)
    (start count : ForcingSeedRate) (cuts word mean : Fin 2 → ForcingSeedRate)
    (chart : Fin 2 → ℝ≥0) (t : Fin 2) (extra : ℝ≥0) :
    let after := fun i => if i = t then
      (⟨(mean i).coefficient+extra,(mean i).loss⟩ : ForcingSeedRate) else mean i
    let book := quarticSuccessiveSeedRates j N T mask start count cuts word
    (∀ a, a < t.succ → (book after chart).2 a = (book mean chart).2 a) ∧
      (book after chart).1 t.castSucc = (book mean chart).1 t.castSucc := by
  intro after book
  constructor
  · intro a ha
    fin_cases t <;> fin_cases a <;> first | (exfalso; revert ha; decide) | rfl
  · fin_cases t <;> rfl

theorem history_fine_return_prior (t : Fin 2) (extra : ℝ≥0) :
    let raised := historyFineReturnBook cost t extra
    (∀ a, a < t.succ → (bookₛ raised).2 a = (bookₛ cost).2 a) ∧
      (bookₛ raised).1 t.castSucc = (bookₛ cost).1 t.castSucc := by
  intro raised
  let quote := pricesₛ cost
  let word := fun i : Fin 2 =>
    (prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis (ratesₛ i.castSucc) (quarticFeedbackBase m depthₛ i.castSucc)
      depthₛ (quote.det i.castSucc)).2
  exact history_prior_rates j (quarticFeedbackSourceOrder m depthₛ) (fun _ => 1)
    quote.mask quote.primary quote.primaryCount (fun _ => ForcingSeedRate.fixed cutsₛ)
    word cost.mean quote.chart t extra

#print axioms history_fine_return_prior

theorem history_fine_return_book (t : Fin 2) (count rate : ForcingSeedRate) :
    let quote := pricesₛ cost
    let word := (prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis (ratesₛ t.castSucc) (quarticFeedbackBase m depthₛ t.castSucc) depthₛ (quote.det t.castSucc)).2
    let pair := ((bookₛ cost).1 t.castSucc).positiveRate.times word
    let many := mixedActiveSeedRate (t.val+2) quote.primaryCount (ForcingSeedRate.fixed cutsₛ) pair
    let combined := (count.times rate).plus many
    let fee := (cost.mean t).plus ((ForcingSeedRate.fixed (quote.chart t)).times combined)
    let raised := historyFineReturnBook cost t (quote.chart t * (count.times rate).coefficient)
    parₛ raised = parₛ cost ∧
    (∀ a, a < t.succ → (bookₛ raised).2 a = (bookₛ cost).2 a) ∧
    (bookₛ raised).1 t.castSucc = (bookₛ cost).1 t.castSucc ∧
    ((count.times rate).loss ≤ max (cost.mean t).loss many.loss →
      (bookₛ raised).2 t.succ = fee) := by
  intro quote word pair many combined fee raised
  obtain ⟨past,current⟩ := history_fine_return_prior (q:=q) j β basis atlas win r m raw cost
    t (quote.chart t * (count.times rate).coefficient)
  refine ⟨?_,past,current,?_⟩
  · apply Coefficients.FlagStarRows.SmallPaths.original_native_grid_parameters_of_losses
      (Key₁:=ℕ⊕ℕ) (Atlas₁:=«ι») (codim₁:=q) (Manifold₁:=M) j β basis r m
    · intro a
      rfl
    · rfl
    · rfl
    · intro a
      fin_cases t <;> fin_cases a <;> rfl
  · intro power
    rw [prepaidGridBook_returned j β basis m depthₛ ratesₛ (pricesₛ raised) cutsₛ t,current]
    have selected : (pricesₛ raised).mean t =
        (⟨(cost.mean t).coefficient + quote.chart t*(count.times rate).coefficient,
          (cost.mean t).loss⟩ : ForcingSeedRate) := by
      fin_cases t <;> rfl
    rw [selected]
    exact (history_fine_return_price (cost.mean t) quote.primaryCount (ForcingSeedRate.fixed cutsₛ)
      pair count rate (quote.chart t) (t.val+2) power).symm

#print axioms historyFineReturnBook
#print axioms history_fine_return_price
#print axioms history_fine_return_book

end CriticalEmbedding.Convergence.RegisteredGridSpectrum

import CriticalEmbedding.Convergence.PhysicalCommonMaterialPurchase
import CriticalEmbedding.Coefficients.NativePolarAxisInstallation

/-!
# Electing the native terminal grid at the price of its physical material

Compute the velocity, comparison, width and initial analytic prices before
selecting the block family. The high source estimate is read on the next
grade of that same family.
-/

noncomputable section

open Set Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Convergence

open Endpoint Smoothing Installation Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

namespace TerminalMaterialBlockPrices

def nativeOrder (r : ℕ) (T : TerminalMaterialBlockPrices) : ℕ :=
  max (Checks.outputGrade (blockExponent (r+1))) T.demand

def nativeRows (T : TerminalMaterialBlockPrices) (i : Fin 3) :
    MixedInverseRates × MaterialGridKernelCosts :=
  terminalMaterialRowBooks (T.inverse i) (T.kernel i) (T.row i)

variable {κ «ι» J S V M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (u : Module.Basis J ℝ V) (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)

def nativeRates (T : TerminalMaterialBlockPrices) (i : Fin 3) : MixedInverseRates :=
  MaterialGridKernelCosts.rates u (T.nativeRows i).1

def nativeSampling (r : ℕ) (T : TerminalMaterialBlockPrices) : PhysicalFeedbackParameters n r :=
  pricedGridParameters (κ:=κ) (q:=q) j β u A windows r (T.nativeOrder r) (nativeRates u T) T.bills

def nativeCommonCap (r : ℕ) (T : TerminalMaterialBlockPrices) : ℝ :=
  commonMaterialGridCap (κ:=κ) (q:=q) j β u (fun i ↦ (T.nativeRows i).1)
    (fun i ↦ (T.nativeRows i).2) T.bills A windows r (T.nativeOrder r)

theorem nativeCommonCap_pos (r : ℕ) (T : TerminalMaterialBlockPrices) :
    0 < nativeCommonCap (κ:=κ) (q:=q) j β u A windows r T :=
  (commonMaterialGridCap_spec (κ:=κ) (q:=q) j β u (fun i ↦ (T.nativeRows i).1)
    (fun i ↦ (T.nativeRows i).2) T.bills A windows r (T.nativeOrder r)).1

/-- The three secondary stages use the buffered rates formed from the
same row books as the cap. The last two terms are the primary prices. -/
def nativeTotals (r : ℕ) (T : TerminalMaterialBlockPrices) : ℝ × ℝ :=
  let m := T.nativeOrder r
  let depth := nativeGridFeedbackDepth n r
  let rates := fun i ↦ (nativeRates u T i).buffered
  let grid := prepaidGridRates (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β u r m depth rates
    (T.bills.physicalAtlasPrices A windows.window windows.closed windows.inside r m)
    (nativeGridCountRate «ι» n) (nativeSampling (κ:=κ) (q:=q) j β u A windows r T)
  earlyMixedTotals (κ:=κ) (q:=q) j β u A windows m depth rates grid
    T.bills.primaryCount.coefficient T.primaryMove T.primaryError

end TerminalMaterialBlockPrices

def nativeMaterialVelocity (total : ℕ → ℝ × ℝ) (r : ℕ) : ℝ≥0 :=
  (4 * (total r).1).toNNReal

def nativeMaterialComparison (total : ℕ → ℝ × ℝ) (r : ℕ) : ℝ≥0 :=
  (4 * (total r).2 + 2^(Checks.outputGrade (blockExponent (r+1))) * (10 * (total r).1^2)).toNNReal

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,E n) M] [T2Space M] [CompactSpace M] {«ι» : Type*} [Fintype «ι»]

/-- The physical purchase needs the high source rows, not just the
ordinary local observation. When the requested order fits the next
grade the very same elected rows serve this purchase. -/
theorem nativeMaterialSourcePrices
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    (total : ℕ → ℝ × ℝ) (plan : ℕ → TerminalMaterialBlockPrices)
    (order : ∀ r, (plan r).demand ≤ Checks.outputGrade (blockExponent (r+1)))
    (ticket : ObservedQuarticBlockPrices B (nativeMaterialComparison total) (nativeMaterialVelocity total))
    (higher : ∀ r, CorrectionSourceObservation A (B.block r)
      (quarticFeedbackOrder (B.block (r+1)).grade (nativeGridFeedbackDepth n r))) :
    (∀ r, (B.block r).grade = Checks.outputGrade (blockExponent r) ∧
      (B.block r).ε = blockExponent r/2048) ∧
    (∀ r, CorrectionSourceObservation A (B.block r)
      (quarticFeedbackOrder ((plan r).nativeOrder r) (nativeGridFeedbackDepth n r))) ∧
    (∀ r, 4*(total r).1 ≤ (B.block r).velocityPrice) ∧
    (∀ r, 4*(total r).2 + 2^(Checks.outputGrade (blockExponent (r+1))) * (10*(total r).1^2)
      ≤ (B.block r).comparisonPrice) := by
  refine ⟨fun r ↦ ⟨(ticket.prices r).1,(ticket.prices r).2.1⟩,?_,?_,?_⟩
  · intro r
    have source := higher r
    rw [(ticket.prices (r+1)).1] at source
    rw [TerminalMaterialBlockPrices.nativeOrder,max_eq_left (order r)]
    exact source
  · intro r
    rw [(ticket.prices r).2.2.2]
    exact Real.le_coe_toNNReal _
  · intro r
    rw [(ticket.prices r).2.2.1]
    exact Real.le_coe_toNNReal _

#print axioms TerminalMaterialBlockPrices.nativeCommonCap_pos
#print axioms nativeMaterialSourcePrices

end CriticalEmbedding.Convergence

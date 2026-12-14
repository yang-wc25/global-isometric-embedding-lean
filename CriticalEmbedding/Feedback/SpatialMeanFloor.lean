import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-!
# The mean costs already contained in a spatial quote

The elected atlas, buffering and seed purchases leave the two mean
entries unchanged. Every extra summand of the mixed quote is nonnegative.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

variable {«ι» J S F M : Type*} {n q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Key" => (ℕ ⊕ ℕ)

theorem earlyMixedPrice_pays_means
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (A : BufferedScalarAtlas «ι» n M) (P : MixedPriceGeometry A)
    (R : MixedInverseRates) (c : MixedStageRates) (m depth degree : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (c.meanMovement:ℝ) ≤ (earlyMixedPrice (κ:=Key) (q:=q) j dual basis A P R c m depth degree p).1 ∧
    (c.meanError:ℝ) ≤ (earlyMixedPrice (κ:=Key) (q:=q) j dual basis A P R c m depth degree p).2 := by
  have inverse := mixedUnitFees_spec (κ:=Key) («ι»:=«ι») (q:=q) (M:=M) j dual basis R m depth
  have hC := zero_le_one.trans inverse.1
  have hK := inverse.2.1
  have hT : 0 ≤ A.integerPacketTransitionCost P.window P.closed P.inside m :=
    zero_le_one.trans (A.integerPacketTransitionCost_spec P.window P.closed P.inside m).1
  constructor <;>
    dsimp only [earlyMixedPrice,mixedMovementPrice,mixedLastPrice,packetTransitionPrice,packetTransportPrice] <;>
    apply le_add_of_nonneg_right <;>
    positivity

/-- The two bounds concern the exact nonnegative prices used by the
feedback continuation. They hold before any incoming state is selected. -/
theorem spatialFeedbackPrices_pays_means
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) (i : Fin 3) :
    let price := spatialFeedbackPrices (q:=q) j dual basis A windows r m inverse cost i
    (cost.meanMovement i:ℝ) ≤ (price.1.toNNReal:ℝ) ∧
    (cost.meanError i:ℝ) ≤ (price.2.toNNReal:ℝ) := by
  intro price
  let rates := fun i ↦ MaterialGridKernelCosts.rates basis (inverse i)
  let buffered := fun i ↦ (rates i).buffered
  let prices := cost.physicalAtlasPrices A windows.window windows.closed windows.inside r m
  let pars := pricedGridParameters (κ:=Key) (q:=q) j dual basis A windows r m rates cost
  let depth := nativeGridFeedbackDepth n r
  let stages := prepaidGridRates (κ:=Key) («ι»:=«ι») (q:=q) (M:=M) j dual basis
    r m depth buffered prices (nativeGridCountRate «ι» n) pars
  have paid : (cost.meanMovement i:ℝ) ≤ price.1 ∧ (cost.meanError i:ℝ) ≤ price.2 :=
    earlyMixedPrice_pays_means (q:=q) j dual basis A windows (buffered i) (stages i)
      (quarticFeedbackBase m depth i) depth (i.val+2) cost.primaryCount.coefficient.property
  exact ⟨paid.1.trans (Real.le_coe_toNNReal _),paid.2.trans (Real.le_coe_toNNReal _)⟩

#print axioms earlyMixedPrice_pays_means
#print axioms spatialFeedbackPrices_pays_means
end CriticalEmbedding.Convergence
end

import CriticalEmbedding.NewBatch09.FiniteAtlasJetLimit
import CriticalEmbedding.NewBatch09.CompactObservationAtlas
import CriticalEmbedding.NewBatch09.CompactMetricJetLimit

/-! Independent checks of coverage, order zero and the pinned atlas norm. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators

namespace CriticalEmbedding.NewBatch09

/-- The empty family of actual chart domains covers the empty manifold. -/
theorem empty_source_observation {M H : Type*} [TopologicalSpace M] [TopologicalSpace H]
    [ChartedSpace H M] [IsEmpty M] (W : M → Set H) : IsObservationAtlas W ∅ := by
  constructor
  · intro i
    exact isEmptyElim (i : M)
  · intro x _
    exact isEmptyElim x

/-- The exported literal norm gives zero at every order on an empty atlas. -/
theorem empty_atlas_literal_norm (j : ℕ) (f : Fin 0 → ℝ → ℝ) (W : Fin 0 → Set ℝ) :
    GlobalEmbedding.Initialization.finiteAtlasCjNorm j f W = 0 :=
  GlobalEmbedding.Initialization.finiteAtlasCjNorm_empty j f W

/-- At order zero the chart term in the literal atlas norm sees function
values; a zeroth-order residual cannot disappear by taking the empty jet sum. -/
theorem zero_order_chart_value_sup {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : E → V) (W : Set E) :
    GlobalEmbedding.Paper.finiteCjNorm 0 f W =
      sSup (insert 0 (Set.range (fun x : W => ‖f x‖))) := by
  simp [GlobalEmbedding.Paper.finiteCjNorm]

/-- The finite price also retains every observable order-zero contribution. -/
theorem zero_order_atlas_price {ι : Type*} [Fintype ι] (b : ι → ℕ → ℕ → ℝ) (l : ℕ) :
    finiteAtlasJetPrice b 0 l = ∑ i, b i 0 l := by
  simp [finiteAtlasJetPrice]

#check @GlobalEmbedding.Initialization.finiteAtlasCjNorm
#check @GlobalEmbedding.Initialization.finiteAtlasCjNorm_le_sum_of_jet_bounds
#check @finiteObservationAtlas_with_data
#check @finiteAtlasCjNorm_tendsto_zero_of_jet_prices
#check @finiteBlocks_originalResidual_finiteAtlasCjNorm_tendsto

#print axioms GlobalEmbedding.Paper.finiteCjNorm
#print axioms GlobalEmbedding.Initialization.finiteAtlasCjNorm
#print axioms GlobalEmbedding.Initialization.finiteAtlasCjNorm_empty
#print axioms GlobalEmbedding.Initialization.finiteAtlasCjNorm_le_sum_of_jet_bounds
#print axioms chartObservation
#print axioms IsObservationAtlas
#print axioms finiteObservationAtlas
#print axioms finiteObservationAtlas_with_data
#print axioms finiteAtlasJetPrice
#print axioms finiteAtlasJetPrice_nonneg
#print axioms finiteAtlasJetPrice_tendsto
#print axioms finiteAtlasCjNorm_le_jet_prices
#print axioms finiteAtlasCjNorm_tendsto_zero_of_jet_prices
#print axioms finiteBlocks_originalResidual_finiteAtlasCjNorm_tendsto
#print axioms empty_source_observation
#print axioms empty_atlas_literal_norm
#print axioms zero_order_chart_value_sup
#print axioms zero_order_atlas_price

end CriticalEmbedding.NewBatch09

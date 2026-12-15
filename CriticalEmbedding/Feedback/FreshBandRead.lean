import CriticalEmbedding.Feedback.BandPacket
import CriticalEmbedding.Feedback.HistoryGridPurchase
import CriticalEmbedding.Feedback.PhysicalCompactBook

/-! The zero coefficient at the quadratic stage of the measured band
construction. No reconstruction of the first band, no new sampling rule,
and no change of the chosen amplitude, law, or phases. -/

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n depth : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key₀ idx n M
local notation "Weight₀" => MixedPhysicalWeight Key₀ n M
local notation "X₀" => CriticalEmbedding.E n
local notation "first₀" => ((0:Fin 2).castSucc)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance bandReadFin (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ))
    (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

/-- This is an input to the universal raw-book binder, not a repricing
of an existing witness. All higher mean error entries stay unchanged. -/
def broadFirstTariff (seed : NativeGridSeedCosts) : NativeGridSeedCosts :=
  { seed with meanError := fun i => if i=0 then 1 else seed.meanError i }

theorem broad_first_split (seed : NativeGridSeedCosts) (N:ℕ) :
    let book := compactPhysicalBook (historyFirstBook N (broadFirstTariff seed))
    (book.meanMovement 0 : ℝ) = 3 ∧ (book.meanError 0 : ℝ) = 1 ∧
    ∀ i:Fin 3, i ≠ 0 → book.meanError i = seed.meanError i := by
  intro book
  refine ⟨(compact_physical_book _).1,?_,?_⟩
  · simp [book, compactPhysicalBook, historyFirstBook, broadFirstTariff]
  · intro i ne
    simp [book, compactPhysicalBook, historyFirstBook, broadFirstTariff, ne]

/-- When the primary costs are provided on the literal bands, the first
field and every label coincide definitionally with the measured total. -/
theorem total_primary_selected
    (family : Fin depth → PhysicalBand n M) (scales : Fin depth → ℝ)
    (site : Site₀) (phase : Key₀ → M → ℝ) (wave₀ : Key₀ → ℝ) (r m₀ : ℕ)
    (prim : SampledPrimaryCosts (fixedLabelCells (Fintype.card (Label family)))
      (primaryAtomicLaw (mass family scales)) id (raw family) (wave family)
      (site.withMaterialPhases phase wave₀) m₀ (nativeGridFeedbackDepth n r) 1 1) :
    (prim.components (fixedLabelCells (Fintype.card (Label family)))
      (primaryAtomicLaw (mass family scales)) id (raw family) (wave family)).selected =
      total family scales := rfl

section Measured
variable {q : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (family : Fin depth → PhysicalBand n M) (scales : Fin depth → ℝ)
    (stage m : ℕ) (rates : Fin 3 → MixedInverseRates) (seed : NativeGridSeedCosts)

local notation "U₁" => (total family scales)
local notation "N₁" => (quarticFeedbackBase m (nativeGridFeedbackDepth n stage) ((0:Fin 2).castSucc))
local notation "book₁" => (compactPhysicalBook (historyFirstBook N₁ (broadFirstTariff seed)))

/-- Specialize the original all-phase supply at the actual family itself.
This choice is made without any spectrum, cut, or set of packet reads. -/
def broad_measured_read
    (supply : ∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (tune : (ℕ ⊕ ℕ) → ℝ)
      (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M),
      Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase tune
        stage m rates book₁ U₁ V Z ((0:Fin 2).castSucc)))
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (tune : (ℕ ⊕ ℕ) → ℝ) :
    MaterialGridMeanData (q:=q) stress dual basis site phase tune
      stage m rates book₁ U₁ U₁ U₁ ((0:Fin 2).castSucc) :=
  Classical.choice (supply phase tune U₁ U₁)

variable (phase : (ℕ ⊕ ℕ) → M → ℝ) (tune : (ℕ ⊕ ℕ) → ℝ)
    (μ : MaterialGridMeanData (q:=q) stress dual basis site phase tune
      stage m rates book₁ U₁ U₁ U₁ ((0:Fin 2).castSucc))
    {Cut : Type*} [Fintype Cut]
local notation "L₁" => (site.withMaterialPhases phase tune)

/-- Use the same mean for every complete read. No field except the two
mean prices is modified. -/
theorem fresh_band_mean
    (G : RegisteredGridSpectrum (M:=M) (n:=n) (site.withMaterialPhases phase tune)
      (total family scales) (total family scales) (total family scales) ((0:Fin 2).castSucc) Cut)
    (data : QuarticComponentData n idx (RegisteredGridSpectrum.count (M:=M) (n:=n) G))
    (reads : ∀ a, RegisteredGridSpectrum.reads (M:=M) (n:=n) G data a) :
    let paid :=
      {data with meanValue := μ.value, meanError := μ.error}
    ((book₁).meanMovement ((0:Fin 2).castSucc) : ℝ) ≤ 3 ∧
    ((book₁).meanError ((0:Fin 2).castSucc) : ℝ) ≤ 3 ∧
    (∀ a, RegisteredGridSpectrum.reads (M:=M) (n:=n) G paid a) ∧
    QuarticComponentData.MeanReady (M:=M) paid (L₁).chart (L₁).obs
      (mixedLowerForcing (L₁).demand (U₁).weight (U₁).weight (U₁).weight ((0:Fin 2).castSucc))
      (L₁).reference (L₁).σ (L₁).δ N₁ (finiteNormalMean Finset.univ μ.summands) := by
  intro paid
  have same : ∀ a, RegisteredGridSpectrum.reads (M:=M) (n:=n) G paid a := by
    intro a b z hz u v
    exact reads a b z hz u v
  have prices := broad_first_split seed N₁
  have unit_le : (1:ℝ) ≤ 3 := by norm_num
  refine ⟨prices.1.le,prices.2.1.le.trans unit_le,same,?_⟩
  exact RegisteredGridSpectrum.physical_mean (M:=M) (q:=q) site phase tune G stress dual basis
    stage m rates book₁ μ paid same rfl rfl
end Measured

#print axioms broad_measured_read
#print axioms broad_first_split
#print axioms total_primary_selected
#print axioms fresh_band_mean
end CriticalEmbedding.Feedback.PhysicalBand
end
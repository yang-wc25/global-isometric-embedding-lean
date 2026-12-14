import CriticalEmbedding.Feedback.HistoryFineReturnBudget
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! # Keep the original solve under the prepaid harmonic reserve

Only an observer coefficient changes. All modes, summands, numerical
movement and error readings, masks, and the physical amplitude bound
are retained for the next stage.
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


theorem history_fine_return_parameters (t : Fin 2) (extra : ℝ≥0) :
    let raised := historyFineReturnBook cost t extra
    parₛ raised = parₛ cost ∧
    (∀ a, a < t.succ → (bookₛ raised).2 a = (bookₛ cost).2 a) ∧
    (bookₛ raised).1 t.castSucc = (bookₛ cost).1 t.castSucc ∧
    (∀ fraction : {s : ℝ // 0 < s},
      pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=q) j β basis atlas win r m raw raised fraction =
        pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=q) j β basis atlas win r m raw cost fraction) ∧
    ∀ i, (raised.mean i).loss = (cost.mean i).loss ∧
      (cost.mean i).coefficient ≤ (raised.mean i).coefficient := by
  intro raised
  obtain ⟨past,current⟩ := history_fine_return_prior (q:=q) j β basis atlas win r m raw cost t extra
  refine ⟨?_,past,current,fun _ => rfl,?_⟩
  · apply Coefficients.FlagStarRows.SmallPaths.original_native_grid_parameters_of_losses
      (Key₁:=ℕ⊕ℕ) (Atlas₁:=«ι») (codim₁:=q) (Manifold₁:=M) j β basis r m
    · intro a
      rfl
    · rfl
    · rfl
    · intro a
      fin_cases t <;> fin_cases a <;> rfl
  · intro i
    by_cases hit : i = t
    · subst i
      simp [raised,historyFineReturnBook]
    · simp [raised,historyFineReturnBook,hit]

#print axioms history_fine_return_parameters

variable {Cut : Type*} [Fintype Cut] {U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M} {i : Fin 3}
    (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M) (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (t : Fin 2) (extra : ℝ≥0)
local notation "raisedₛ" => historyFineReturnBook cost t extra

def historyFineReturnMean
    (old : MaterialGridMeanData (q:=q) j β basis site phase wave r m raw cost U V Z i) :
    MaterialGridMeanData (q:=q) j β basis site phase wave r m raw raisedₛ U V Z i := by
  refine ⟨old.count,old.summands,old.value,old.error,old.movement,old.remaining,old.paidPosition,
    old.paidError,?_⟩
  intro a ha o z hz
  obtain ⟨fee,paid,regular⟩ := old.jets a ha o z hz
  let W : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
  let P := fun K => pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j β basis site.atlas W r m raw K
  have info := history_fine_return_parameters (q:=q) j β basis site.atlas W r m raw cost t extra
  have same : P raisedₛ = P cost := info.1
  obtain ⟨loss,le⟩ := info.2.2.2.2 a
  refine ⟨fee,?_,regular⟩
  change ((raisedₛ).mean a).Pays site.amplitude site.δ
    ((P raisedₛ).β+(P raisedₛ).η) (a.val+1) (∑ u,fee u)
  rw [same]
  refine ⟨paid.nonneg,paid.bound.trans ?_⟩
  unfold ForcingSeedRate.value
  rw [loss]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr le)
    (Real.rpow_nonneg site.positive.le _)) (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)

def historyFineReturnStage
    (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw cost U V Z i Cut) :
    RegisteredSplitStage (q:=q) j β basis site phase wave r m raw raisedₛ U V Z i Cut :=
  ⟨A.spectrum,historyFineReturnMean j β basis r m raw cost site phase wave t extra A.mean,
    A.data,A.modes,A.read,A.value,A.error,A.movement,A.comparison,
    A.singleMode,A.mixedMode,A.singlePrice,A.mixedPrice⟩

theorem history_fine_return_output
    (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m raw cost U V Z i Cut) :
    let B := historyFineReturnStage j β basis r m raw cost site phase wave t extra A
    B.spectrum = A.spectrum ∧ B.output = A.output ∧ B.mean.value = A.mean.value ∧
      B.mean.error = A.mean.error := ⟨rfl,rfl,rfl,rfl⟩

#print axioms historyFineReturnMean
#print axioms historyFineReturnStage
#print axioms history_fine_return_output

end CriticalEmbedding.Convergence.RegisteredGridSpectrum

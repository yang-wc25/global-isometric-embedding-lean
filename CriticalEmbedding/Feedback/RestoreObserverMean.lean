import CriticalEmbedding.Feedback.SpatialObserverWindow
import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain

/-!
# Restore the first mean after estimating on the collar

The observed tensor, reference, primary and all material phases are
literally unchanged. The observer window enters the receiver estimate
only through the selected parameters. These agree by the prepaid losses.
-/

noncomputable section
open Set Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal BigOperators

namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Correction.Phase1 Installation

variable {idx J S F M : Type*} {n q : ℕ} [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]

/-- The same list of normal sections, with the same observer values and
the same two uncombined errors, supplies the receiver on the old window. -/
def MaterialGridMeanData.restoreFirstObserver
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (collar : MaterialPhaseCollar site.atlas site.window)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (r m : ℕ)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (old : MaterialGridMeanData (q:=q) j dual basis (site.onObserverWindow collar)
      phase wave r m rates cost U U U 0) :
    MaterialGridMeanData (q:=q) j dual basis site phase wave r m rates cost U U U 0 where
  count := old.count
  summands := old.summands
  value := old.value
  error := old.error
  movement := old.movement
  remaining := old.remaining
  paidPosition := old.paidPosition
  paidError := old.paidError
  jets := by
    intro l eq a z hz
    obtain ⟨fee,paid,jets⟩ := old.jets l eq a z hz
    refine ⟨fee,?_,jets⟩
    let oldGeometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let params := pricedGridParameters (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis site.atlas
      oldGeometry r m rates cost
    let large := pricedGridParameters (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis site.atlas
      collar.observerGeometry r m rates cost
    have equal : large = params :=
      MixedPhysicalSite.observer_parameters (q:=q) j dual basis site collar r m rates cost
    change (cost.mean l).Pays site.amplitude site.δ (large.β+large.η) (l.val+1) (∑ u, fee u) at paid
    rw [equal] at paid
    exact paid

end CriticalEmbedding.Convergence
end

import CriticalEmbedding.NewBatch09.OriginalMetricJetTails
import CriticalEmbedding.NewBatch09.CompactObservationAtlas
import CriticalEmbedding.NewBatch09.FiniteAtlasJetLimit

/-!
# Finite-atlas convergence of the difference of original metric residuals

For compact M and the physical block estimates on one sequence F,U, one finite
cover by genuine charts observes every prefix and every derivative order. In
those fixed charts, the original finiteAtlasCjNorm of the difference between
the limiting residual and the lth residual tends to zero for every j.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open Set Filter Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.NewBatch09
open Installation Convergence.Smoothing GlobalEmbedding.Initialization

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [CompactSpace M]
local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- One finite atlas of actual chart windows witnesses C^j convergence for
all j including zero. The fields on those windows are precisely the given
metric's residuals against the limit and the finite physical prefixes. -/
theorem finiteBlocks_originalResidual_finiteAtlasCjNorm_tendsto
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : M → V) (hF : ContMDiff IM IV ∞ F) (U : ℕ → M → V)
    (t quota : ℕ → ℝ) (B : ℕ → Finset ℕ) (grade : ℕ → ℕ)
    (hgrade : Tendsto grade atTop atTop) (ht0 : 0 ≤ t) (hq : Summable quota)
    (hcover : ∀ j, ∃! r, j ∈ B r) (hblock : ∀ r, ∑ j ∈ B r, t j ≤ quota r)
    (hchart : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ r, k ≤ grade r → ∀ j ∈ B r, ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) O y‖ ≤ C * t j)) :
    ∃ (W : M → Set (E n)) (I : Finset M), IsObservationAtlas W I ∧
      ∀ j : ℕ, Tendsto (fun l : ℕ => finiteAtlasCjNorm j (fun (i : I) y =>
        chartTensorField (chartAt (E n) (i : M)) (originalResidual g (fun p => F p + ∑' m, U m p)) y -
        chartTensorField (chartAt (E n) (i : M))
          (originalResidual g (fun p => F p + ∑ m ∈ Finset.range l, U m p)) y)
        (fun i : I => W i.val)) atTop (𝓝 0) := by
  classical
  choose W a hopen hx hK htarget _ha _ha0 hrate _hcost hjet using
    (fun x : M => finiteBlocks_originalResidualJetTails g F hF U t quota B grade hgrade ht0 hq
      hcover hblock hchart x)
  obtain ⟨I, hI⟩ := finiteObservationAtlas W hopen hx hK htarget
  let f (l : ℕ) (i : I) (y : E n) :=
    chartTensorField (chartAt (E n) (i : M)) (originalResidual g (fun p => F p + ∑' m, U m p)) y -
    chartTensorField (chartAt (E n) (i : M))
      (originalResidual g (fun p => F p + ∑ m ∈ Finset.range l, U m p)) y
  let b (i : I) (k l : ℕ) := tensorGramTailPrice (a i.val) k (Finset.range (l+1)) (Finset.range (l+1))
  have hb0 (i : I) (k l : ℕ) : 0 ≤ b i k l :=
    (norm_nonneg _).trans (hjet i.val k l _ (hx i.val))
  have hj (i : I) (k l : ℕ) (y : E n) (hy : y ∈ W i.val) :
      ‖iteratedFDeriv ℝ k (f l i) y‖ ≤ b i k l := by
    rw [← iteratedFDerivWithin_of_isOpen _ (hopen i.val) hy]
    exact hjet i.val k l y hy
  exact ⟨W, I, hI, fun j => finiteAtlasCjNorm_tendsto_zero_of_jet_prices f
    (fun i : I => W i.val) b hb0 hj (fun i k => hrate i.val k) j⟩

end CriticalEmbedding.NewBatch09

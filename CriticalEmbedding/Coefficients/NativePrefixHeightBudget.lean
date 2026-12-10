import CriticalEmbedding.Convergence.ManifoldScalarSmoothing
import CriticalEmbedding.Endpoint.PhysicalAssembly

/-! The actual complete history with a prescribed projected height.
The initial chart floor is taken in the chosen physical atlas and all
position and derivative bounds are for the same realized maps. -/

noncomputable section

open Set Filter Function Bundle Manifold GlobalEmbedding.Paper
open scoped BigOperators ContDiff InnerProductSpace Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Convergence Convergence.Smoothing GlobalEmbedding.Offline
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

variable {n m k h : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold (IM n) ∞ M] [CompactSpace M] [T2Space M]

/-- The chart supports that control the terminal differential cover the
original manifold. In particular it suffices to buy that differential
on the compact cutoff supports, even for overlaps of several charts. -/
theorem buffered_cutoff_cover [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M) (x : M) :
    ∃ i : «ι»,∃ y∈tsupport (atlas.cutoff i),(atlas.chart i).symm y=x := by
  obtain ⟨i,pos⟩ := atlas.part.exists_pos_of_mem (mem_univ x)
  have active : x∈tsupport (atlas.part i) := subset_tsupport _ pos.ne'
  have one := atlas.plateau i x active (Metric.mem_ball_self atlas.radius_pos)
  exact ⟨i,atlas.chart i x,subset_tsupport _ (ne_of_eq_of_ne one one_ne_zero),
    (atlas.chart i).left_inv (atlas.subordinate i active)⟩

/-- The geometric conclusion for the distance of the original metric. -/
theorem installed_projected_height (g : Reference.Draft.Metric n M)
    (P : Eu (criticalDim n) →L[ℝ] Eu h) (base : M → Eu h) (last : M → Eu (criticalDim n))
    (cb db : ℝ) (I : FiniteInstallationTo g base P last (cb/2) (db/4))
    (smooth : ContMDiff (IM n) (IM (criticalDim n)) ∞ last) :
    letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist (IM n) x y).toReal
    Reference.Draft.heightMargins base d cb db →
      Reference.Draft.heightMargins (P ∘ last) d (cb/2) (db/2) ∧ IsClosedEmbedding last := by
  letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d margin
  have retain : Reference.Draft.heightMargins (P ∘ last) d (cb/2) (db/2) := by
    simpa only [Function.comp_def,show cb-cb/2=cb/2 by ring,show db-2*(db/4)=db/2 by ring] using
      I.heightMargins margin (by linarith only [margin.1]) (by linarith only [margin.2.1])
  refine ⟨retain,smooth.continuous.isClosedEmbedding ?_⟩
  intro x y hxy
  exact Reference.injective_of_heightMargins retain (congrArg P hxy)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

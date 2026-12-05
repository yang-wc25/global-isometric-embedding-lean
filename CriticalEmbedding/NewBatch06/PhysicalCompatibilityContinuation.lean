import CriticalEmbedding.NewBatch06.PhysicalCompatibilityChart
import CriticalEmbedding.SignedPencils.P04.CompatibilityNeighborhood
import Mathlib.Analysis.Matrix.Normed

/-! # The nearby root of the actual physical compatibility chart

Only the values of the varying real-linear tables on the fixed two right
vectors need to be smooth. Their finite contractions supply the two tables
in the published smooth-root theorem.
-/

noncomputable section
open Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

open CriticalEmbedding.SignedPencils.P04

variable {E W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup W] [Module ℝ W] [Fintype ι]

/-- Smoothness of the four evaluated matrix families gives smoothness of the
entire real two-by-two contraction table on a common neighborhood. -/
theorem eventually_contDiffAt_rightPhysicalTable
    (X F : E → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) (x₀ : E)
    (hX : ∀ v : Fin 2, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => X y (b v)) x)
    (hF : ∀ v : Fin 2, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => F y (b v)) x)
    (i j : Fin 2) :
    ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => rightPhysicalTable (X y) (F y) b i j) x := by
  filter_upwards [eventually_all.2 hX, eventually_all.2 hF] with x hXx hFx
  apply contDiffAt_pi.mpr
  intro v
  apply contDiffAt_pi.mpr
  intro w
  apply ContDiffAt.sum
  intro k _
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp (hFx v) k) j).mul
    (contDiffAt_pi.mp (contDiffAt_pi.mp (hXx w) k) i)

/-- The simple root in the physical right chart has one smooth branch on a
neighborhood, with uniqueness in a joint neighborhood of the base mark and zero. -/
theorem exists_nearby_smooth_physical_compatibility_root
    (X F : E → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) (x₀ : E)
    (hX : ∀ v : Fin 2, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => X y (b v)) x)
    (hF : ∀ v : Fin 2, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => F y (b v)) x)
    (hroot : ((physicalRightColumns (X x₀) b).transpose * physicalRightColumns (F x₀) b -
      (physicalRightColumns (F x₀) b).transpose * physicalRightColumns (X x₀) b) 0 1 = 0)
    (him : (phaseRowGram (physicalRightColumns (X x₀) b) (physicalRightColumns (F x₀) b)
      0 1).im ≠ 0) :
    ∃ g : E → ℂ, g x₀ = 0 ∧ (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ g x) ∧
      (∀ᶠ x in 𝓝 x₀, physicalCompatibilityCurve
        (physicalRightColumns (X x) b) (physicalRightColumns (F x) b) (g x) = 0) ∧
      ∀ᶠ w : E × ℂ in 𝓝 (x₀, 0), physicalCompatibilityCurve
        (physicalRightColumns (X w.1) b) (physicalRightColumns (F w.1) b) w.2 = 0 ↔
          g w.1 = w.2 := by
  let T (i j : Fin 2) (x : E) := rightPhysicalTable (X x) (F x) b i j
  have hz : compatibilityChart (T 0 1 x₀) (T 1 0 x₀) 0 = 0 := by
    simpa [T, compatibilityChart_eq_physicalCurve, physicalCompatibilityCurve, rightChartColumns]
      using hroot
  have hi : (hermitianOffDiagonal (T 0 1 x₀) (T 1 0 x₀)).im ≠ 0 := by
    simpa only [T, hermitianOffDiagonal_eq_phaseRowGram] using him
  obtain ⟨g, hg, hs, hzero, hgraph⟩ := exists_nearby_smooth_compatibility_root
    (T 0 1) (T 1 0) x₀
    (eventually_contDiffAt_rightPhysicalTable X F b x₀ hX hF 0 1)
    (eventually_contDiffAt_rightPhysicalTable X F b x₀ hX hF 1 0) hz hi
  exact ⟨g, hg, hs, by simpa only [T, compatibilityChart_eq_physicalCurve] using hzero,
    by simpa only [T, compatibilityChart_eq_physicalCurve] using hgraph⟩

end CriticalEmbedding.NewBatch06

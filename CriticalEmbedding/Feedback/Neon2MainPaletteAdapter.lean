import CriticalEmbedding.Feedback.Neon2MainStageGlue
import CriticalEmbedding.Feedback.Neon2TwoBandMarginPaletteBridge

/-!
# Enlarged-Room Palette Coefficients for Stages 0, 1, and 2 (`Neon2MainPaletteAdapter`)

Ultra-lightweight connector providing the pre-state `ℝ≥0` enlarged-room halo factors and palette
count coefficients (`band0EnlargedHaloWidthFactor`, `band0EnlargedHaloStepFactor`,
`band1EnlargedHaloFactor`, `band0EnlargedPaletteCoeff`, `band1EnlargedPaletteCoeff`) consumed by
`Neon2MainTwoBandCarrierGlue` and `Neon2MainStageClosure`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainPaletteAdapter

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly
open CriticalEmbedding.Feedback.Neon2TwoBandMarginPalette
open CriticalEmbedding.Feedback.Neon2MainStageGlue

section EnlargedPaletteBounds

universe uM uL

variable {n : ℕ}

/-- Band-0 enlarged halo-to-bump-width factor (`2 + A_cmp * (2 * A_cmp * (A_cmp + 1) + 2)`). -/
def band0EnlargedHaloWidthFactor (A_cmp : ℝ) : ℝ :=
  2 + A_cmp * (2 * A_cmp * (A_cmp + 1) + 2)

theorem band0EnlargedHaloWidthFactor_nonneg {A_cmp : ℝ} (hA : 0 ≤ A_cmp) :
    0 ≤ band0EnlargedHaloWidthFactor A_cmp := by
  unfold band0EnlargedHaloWidthFactor; positivity

/-- Band-0 enlarged halo-to-step ratio factor
(`2 * √n + A_cmp * (2 * A_cmp * (A_cmp + 1) + 2) * twoBandHarmCoeff n A_cmp`). -/
def band0EnlargedHaloStepFactor (n : ℕ) (A_cmp : ℝ) : ℝ :=
  2 * Real.sqrt (n : ℝ) + A_cmp * (2 * A_cmp * (A_cmp + 1) + 2) * (twoBandHarmCoeff n A_cmp : ℝ)

theorem band0EnlargedHaloStepFactor_nonneg (n : ℕ) {A_cmp : ℝ} (hA : 0 ≤ A_cmp) :
    0 ≤ band0EnlargedHaloStepFactor n A_cmp := by
  unfold band0EnlargedHaloStepFactor
  have h1 : 0 ≤ (twoBandHarmCoeff n A_cmp : ℝ) := NNReal.coe_nonneg _
  positivity

/-- Band-1 enlarged halo factor (`(2 + A_cmp * (2 * A_cmp + 2)) * √n`). -/
def band1EnlargedHaloFactor (n : ℕ) (A_cmp : ℝ) : ℝ :=
  (2 + A_cmp * (2 * A_cmp + 2)) * Real.sqrt (n : ℝ)

theorem band1EnlargedHaloFactor_nonneg (n : ℕ) {A_cmp : ℝ} (hA : 0 ≤ A_cmp) :
    0 ≤ band1EnlargedHaloFactor n A_cmp := by
  unfold band1EnlargedHaloFactor; positivity

/-- Pre-state `ℝ≥0` Band-0 enlarged palette coefficient uniformly bounding `G₀`, `G₁`, and `G₂`. -/
def band0EnlargedPaletteCoeff (M : Type uM) (L : Type uL)
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    (A_cmp : ℝ) (hA : 0 ≤ A_cmp) (sheets angles : ℕ) : ℝ≥0 :=
  ⟨((materialClusterRoomPriceAt (n := n) M L (band0EnlargedHaloWidthFactor A_cmp) * sheets * angles : ℕ) : ℝ) *
      (2 * band0EnlargedHaloStepFactor n A_cmp + 5) ^ n,
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [band0EnlargedHaloStepFactor_nonneg n hA]) n)⟩

/-- Pre-state `ℝ≥0` Band-1 enlarged palette coefficient bounding `G₂` Band-1 (`P` & `R`). -/
def band1EnlargedPaletteCoeff (M : Type uM) (L : Type uL)
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    (A_cmp : ℝ) (hA : 0 ≤ A_cmp) (sheets angles : ℕ) : ℝ≥0 :=
  ⟨((materialClusterRoomPriceAt (n := n) M L (band1EnlargedHaloFactor n A_cmp) * sheets * angles : ℕ) : ℝ) *
      (2 * band1EnlargedHaloFactor n A_cmp + 5) ^ n,
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [band1EnlargedHaloFactor_nonneg n hA]) n)⟩

end EnlargedPaletteBounds

#print axioms band0EnlargedHaloWidthFactor_nonneg
#print axioms band0EnlargedHaloStepFactor_nonneg
#print axioms band1EnlargedHaloFactor_nonneg
#print axioms band0EnlargedPaletteCoeff
#print axioms band1EnlargedPaletteCoeff

end CriticalEmbedding.Feedback.Neon2MainPaletteAdapter

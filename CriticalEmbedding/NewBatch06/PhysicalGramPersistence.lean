import CriticalEmbedding.NewBatch06.PhysicalGram
import CriticalEmbedding.SignedPencils.P04.MarkedPhasePivots
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Persistence of the physical position columns and their positive Hermitian pairing. -/

open Filter CriticalEmbedding.SignedPencils.P04
open scoped Topology Matrix ComplexOrder

namespace CriticalEmbedding.NewBatch06

variable {E ι κ : Type*} [TopologicalSpace E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- A positive base Gram provides a pivot for the actual position columns.
Their continuity preserves independence, and the same positive interpolating
weight then gives positive physical Gram throughout a neighborhood. -/
theorem eventually_independent_columns_and_positive_phaseRowGram
    (U V : E → Matrix ι κ ℂ) (H : E → Matrix ι ι ℂ) (x₀ : E)
    (hU : ContinuousAt U x₀) (hT : (phaseRowGram (U x₀) (V x₀)).PosDef)
    (hgraph : ∀ᶠ x in 𝓝 x₀, (H x).transpose = H x ∧ H x * U x = V x ∧
      (phaseImaginaryWeight (H x)).PosDef) :
    ∀ᶠ x in 𝓝 x₀, LinearIndependent ℂ (U x).col ∧ (phaseRowGram (U x) (V x)).PosDef := by
  let Z (j : κ) := ((U x₀).col j, (V x₀).col j)
  have hg : markedPhaseGram Z = phaseRowGram (U x₀) (V x₀) := markedPhaseGram_eq_matrix Z
  obtain ⟨B₀, hpivot⟩ := exists_marked_position_pivot Z (hg.symm ▸ hT)
  change B₀ * U x₀ = 1 at hpivot
  have hleft : Function.LeftInverse B₀.mulVec (U x₀).mulVec := by
    intro v
    rw [Matrix.mulVec_mulVec, hpivot, Matrix.one_mulVec]
  have hbase : LinearIndependent ℂ (U x₀).col := Matrix.mulVec_injective_iff.mp hleft.injective
  have hcols : ContinuousAt (fun x => (U x).col) x₀ :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      continuousAt_pi.mp (continuousAt_pi.mp hU j) i
  have hind : ∀ᶠ x in 𝓝 x₀, LinearIndependent ℂ (U x).col :=
    hcols.tendsto.eventually hbase.eventually
  filter_upwards [hind, hgraph] with x hli hx
  refine ⟨hli, ?_⟩
  rw [phaseRowGram_eq_weighted (H x) (U x) (V x) hx.1 hx.2.1]
  exact hx.2.2.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff.mpr hli)

end CriticalEmbedding.NewBatch06

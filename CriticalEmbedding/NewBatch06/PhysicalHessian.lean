import CriticalEmbedding.NewBatch06.PhysicalCompatibilityForms
import CriticalEmbedding.SignedPencils.P04.MarkedPhaseNeighborhood

/-! Matrix interfaces to positive Hessian interpolation on the actual phase columns. -/

open Filter CriticalEmbedding.SignedPencils.P04
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder

namespace CriticalEmbedding.NewBatch06

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Positive Hermitian and vanishing symplectic pairings of the given tables
produce a symmetric interpolant with positive imaginary weight. -/
theorem exists_physical_hessian (X F : Matrix ι κ ℂ)
    (hT : (phaseRowGram X F).PosDef) (hΩ : phaseCompatibilityMatrix X F = 0) :
    ∃ H : Matrix ι ι ℂ,
      H.transpose = H ∧ H * X = F ∧ (phaseImaginaryWeight H).PosDef := by
  let Z (j : κ) := (X.col j, F.col j)
  have hg : markedPhaseGram Z = phaseRowGram X F := markedPhaseGram_eq_matrix Z
  obtain ⟨H, hH, hXF, hpos⟩ := exists_marked_phase_hessian Z (hg.symm ▸ hT)
    (fun i j => congrFun (congrFun hΩ i) j)
  exact ⟨H, hH, hXF, phaseImaginaryWeight_posDef_of_real_test H hH hpos⟩

/-- Smooth local phase tables with compatible columns and positive Gram at
the mark admit one local smooth symmetric Hessian of positive imaginary weight. -/
theorem exists_smooth_physical_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X F : E → Matrix ι κ ℂ) (e₀ : E)
    (hX : ∀ᶠ e in 𝓝 e₀, ContDiffAt ℝ ∞ X e)
    (hF : ∀ᶠ e in 𝓝 e₀, ContDiffAt ℝ ∞ F e)
    (hΩ : ∀ᶠ e in 𝓝 e₀, phaseCompatibilityMatrix (X e) (F e) = 0)
    (hT : (phaseRowGram (X e₀) (F e₀)).PosDef) :
    ∃ H : E → Matrix ι ι ℂ, ∀ᶠ e in 𝓝 e₀,
      ContDiffAt ℝ ∞ H e ∧ (H e).transpose = H e ∧
        H e * X e = F e ∧ (phaseImaginaryWeight (H e)).PosDef := by
  let Z (e : E) (j : κ) := ((X e).col j, (F e).col j)
  have hg : markedPhaseGram (Z e₀) = phaseRowGram (X e₀) (F e₀) :=
    markedPhaseGram_eq_matrix (Z e₀)
  obtain ⟨H, hH⟩ := exists_smooth_marked_phase_hessian Z e₀ hX hF
    (hΩ.mono fun _ he i j => congrFun (congrFun he i) j) (hg.symm ▸ hT)
  refine ⟨H, ?_⟩
  filter_upwards [hH] with e he
  obtain ⟨hsmooth, hsym, hcol, hpos⟩ := he
  exact ⟨hsmooth, hsym, Matrix.ext fun i j => congrFun (hcol j) i,
    phaseImaginaryWeight_posDef_of_real_test (H e) hsym hpos⟩

end CriticalEmbedding.NewBatch06

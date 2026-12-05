module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Energy and kernel of a square-zero bounded differential and its genuine Hilbert adjoint. -/

public section

namespace CriticalEmbedding.CompactParametrix

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- The differential and its adjoint have orthogonal values on each vector. -/
theorem norm_add_adjoint_sq_of_square_zero (δ : E →L[𝕜] E)
    (hδ : δ.comp δ = 0) (x : E) :
    ‖(δ + δ.adjoint) x‖ ^ 2 = ‖δ x‖ ^ 2 + ‖δ.adjoint x‖ ^ 2 := by
  have hz : δ (δ x) = 0 := DFunLike.congr_fun hδ x
  have horth : inner 𝕜 (δ x) (δ.adjoint x) = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_right, hz, inner_zero_left]
  change ‖δ x + δ.adjoint x‖ ^ 2 = _
  simpa only [pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (δ x) (δ.adjoint x) horth

/-- The harmonic kernel is exactly the intersection of the two actual kernels. -/
theorem ker_add_adjoint_eq_inf_of_square_zero (δ : E →L[𝕜] E)
    (hδ : δ.comp δ = 0) :
    (δ + δ.adjoint).ker = δ.ker ⊓ δ.adjoint.ker := by
  apply SetLike.ext
  intro x
  change δ x + δ.adjoint x = 0 ↔ δ x = 0 ∧ δ.adjoint x = 0
  constructor
  · intro hx
    have hdd : δ (δ x) = 0 := DFunLike.congr_fun hδ x
    have hmem : x ∈ (δ.comp δ.adjoint).ker := by
      change δ (δ.adjoint x) = 0
      simpa only [map_add, hdd, zero_add, map_zero] using congrArg δ hx
    rw [δ.ker_self_comp_adjoint] at hmem
    have hstar : δ.adjoint x = 0 := hmem
    exact ⟨by simpa only [hstar, add_zero] using hx, hstar⟩
  · rintro ⟨hd, hstar⟩
    rw [hd, hstar, add_zero]

end CriticalEmbedding.CompactParametrix

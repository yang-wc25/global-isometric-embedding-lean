module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-! A Schur block of rank at most `k` is an actual product through `Fin k`. -/

public section

namespace CriticalEmbedding.NewBatch01

/-- Factor through a space of the prescribed dimension, including zero and dimensions
strictly larger than the rank. The two index types of the original matrix may differ. -/
theorem exists_rank_factorization {𝕜 m n : Type*} [Field 𝕜] [Fintype m] [Fintype n]
    {k : ℕ} (A : Matrix m n 𝕜) (hA : A.rank ≤ k) :
    ∃ U : Matrix m (Fin k) 𝕜, ∃ V : Matrix (Fin k) n 𝕜, U * V = A := by
  classical
  let T := A.mulVecLin
  have hdim : Module.finrank 𝕜 (LinearMap.range T) ≤ Module.finrank 𝕜 (Fin k → 𝕜) := by
    simpa [Matrix.rank, T] using hA
  obtain ⟨i, hi⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨j, hj⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let u := (LinearMap.range T).subtype.comp j
  let v := i.comp T.rangeRestrict
  refine ⟨LinearMap.toMatrix' u, LinearMap.toMatrix' v, ?_⟩
  rw [← LinearMap.toMatrix'_comp]
  have heq : u.comp v = T := by
    apply LinearMap.ext
    intro x
    exact congrArg (fun w : LinearMap.range T => (w : m → 𝕜))
      (LinearMap.congr_fun hj (T.rangeRestrict x))
  rw [heq]
  exact LinearMap.toMatrix'_toLin' A

end CriticalEmbedding.NewBatch01

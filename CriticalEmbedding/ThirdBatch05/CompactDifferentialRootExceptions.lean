module

public import CriticalEmbedding.ThirdBatch05.ParametrizedRootExceptions

namespace CriticalEmbedding.ThirdBatch05

/-- Parameters with a singular marked zero or two distinct marked zeros form a
closed set when the allowed marks are compact. The derivative is taken in
the ambient mark space, including at boundary points of the mark set. -/
public theorem isClosed_two_or_singular_marked_zero_parameters
    {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set E) (hK : IsCompact K) (f : P × E → F)
    (hf : ∀ (p : P) (z : K), ContDiffAt ℝ 1 f (p, (z : E))) :
    IsClosed {p : P |
      (∃ z : K, f (p, (z : E)) = 0 ∧
        ¬ Function.Injective
          ((fderiv ℝ f (p, (z : E))).comp (ContinuousLinearMap.inr ℝ P E))) ∨
      ∃ a b : K, a ≠ b ∧ f (p, (a : E)) = 0 ∧ f (p, (b : E)) = 0} := by
  exact isClosed_two_or_singular_marked_zero_preimage K hK f id continuous_id hf

end CriticalEmbedding.ThirdBatch05

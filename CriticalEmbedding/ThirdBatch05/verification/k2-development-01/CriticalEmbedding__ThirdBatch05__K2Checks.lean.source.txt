module

public import CriticalEmbedding.ThirdBatch05.CompactDifferentialRootExceptions

/-! Check the full compact-mark contract across independent parameter, mark,
and target universes. The mark derivative is taken in the ambient space. -/

universe uP uE uF

example
    {P : Type uP} {E : Type uE} {F : Type uF}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set E) (hK : IsCompact K) (f : P × E → F)
    (hf : ∀ (p : P) (z : K), ContDiffAt ℝ 1 f (p, (z : E))) :
    IsClosed {p : P |
      (∃ z : K, f (p, (z : E)) = 0 ∧
        ¬ Function.Injective
          ((fderiv ℝ f (p, (z : E))).comp (ContinuousLinearMap.inr ℝ P E))) ∨
      ∃ a b : K, a ≠ b ∧ f (p, (a : E)) = 0 ∧ f (p, (b : E)) = 0} :=
  CriticalEmbedding.ThirdBatch05.isClosed_two_or_singular_marked_zero_parameters K hK f hf

set_option pp.universes true in
#check @CriticalEmbedding.ThirdBatch05.isClosed_two_or_singular_marked_zero_parameters

#print axioms CriticalEmbedding.ThirdBatch05.isClosed_two_or_singular_marked_zero_parameters

module

public import CriticalEmbedding.ThirdBatch05.ParametrizedRootExceptions

/-! Consumers for continuous parameter maps and for restrictions to arbitrary
parameter subsets. Both use derivatives of the original ambient equation. -/

universe uQ uP uE uF

variable {P : Type uP} {E : Type uE} {F : Type uF}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

example {Q : Type uQ} [TopologicalSpace Q]
    (K : Set E) (hK : IsCompact K) (f : P × E → F)
    (g : Q → P) (hg : Continuous g)
    (hf : ∀ (q : Q) (z : K), ContDiffAt ℝ 1 f (g q, (z : E))) :
    IsClosed (g ⁻¹' {p : P |
      (∃ z : K, f (p, (z : E)) = 0 ∧
        ¬ Function.Injective
          ((fderiv ℝ f (p, (z : E))).comp (ContinuousLinearMap.inr ℝ P E))) ∨
      ∃ a b : K, a ≠ b ∧ f (p, (a : E)) = 0 ∧ f (p, (b : E)) = 0}) :=
  CriticalEmbedding.ThirdBatch05.isClosed_two_or_singular_marked_zero_preimage K hK f g hg hf

example (A : Set P) (K : Set E) (hK : IsCompact K) (f : P × E → F)
    (hf : ∀ (q : A) (z : K), ContDiffAt ℝ 1 f ((q : P), (z : E))) :
    IsClosed {q : A |
      (∃ z : K, f ((q : P), (z : E)) = 0 ∧
        ¬ Function.Injective
          ((fderiv ℝ f ((q : P), (z : E))).comp (ContinuousLinearMap.inr ℝ P E))) ∨
      ∃ a b : K, a ≠ b ∧ f ((q : P), (a : E)) = 0 ∧ f ((q : P), (b : E)) = 0} :=
  CriticalEmbedding.ThirdBatch05.isClosed_two_or_singular_marked_zero_preimage
    K hK f (Subtype.val : A → P) continuous_subtype_val hf

set_option pp.universes true in
#check @CriticalEmbedding.ThirdBatch05.isClosed_two_or_singular_marked_zero_preimage

#print axioms CriticalEmbedding.ThirdBatch05.isClosed_two_or_singular_marked_zero_preimage

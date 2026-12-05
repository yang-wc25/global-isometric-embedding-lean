module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space

/-! The Hilbert adjoint of multiplication by an essentially bounded scalar symbol. -/

public section

open MeasureTheory
open scoped ENNReal

namespace CriticalEmbedding.CompactParametrix

/-- Taking the Hilbert adjoint of Hölder multiplication conjugates the symbol. -/
theorem adjoint_holderL_mul {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    (μ : MeasureTheory.Measure α) (f : MeasureTheory.Lp 𝕜 ∞ μ) :
    (((ContinuousLinearMap.mul 𝕜 𝕜).holderL μ ∞ 2 2) f).adjoint =
      ((ContinuousLinearMap.mul 𝕜 𝕜).holderL μ ∞ 2 2) (star f) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.mul 𝕜 𝕜).coeFn_holder (r := 2) (star f) x,
    (ContinuousLinearMap.mul 𝕜 𝕜).coeFn_holder (r := 2) f y, Lp.coeFn_star f]
    with a hleft hright hstar
  change (star f) a = star (f a) at hstar
  change inner 𝕜 (((ContinuousLinearMap.mul 𝕜 𝕜).holder 2 (star f) x) a) (y a) =
    inner 𝕜 (x a) (((ContinuousLinearMap.mul 𝕜 𝕜).holder 2 f y) a)
  rw [hleft, hright]
  change inner 𝕜 ((star f) a * x a) (y a) = inner 𝕜 (x a) (f a * y a)
  rw [hstar]
  simp only [RCLike.inner_apply']
  change star (star (f a) * x a) * y a = star (x a) * (f a * y a)
  rw [star_mul, star_star, mul_assoc]

end CriticalEmbedding.CompactParametrix

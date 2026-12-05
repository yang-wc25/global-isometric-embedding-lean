import CriticalEmbedding.SignedPencils.P02.TautologicalProjector

namespace CriticalEmbedding.SignedPencils.P02

open Metric

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem projectiveTensorProjector_add (p q : E →L[ℝ] E) (x : ProjectiveTestPlane V) :
    projectiveTensorProjector (p+q) x = projectiveTensorProjector p x + projectiveTensorProjector q x := by
  induction x using Quotient.inductionOn with | _ u =>
  apply ContinuousLinearMap.ext
  intro f
  change tautologicalEmbed u.val (p (f u.val) + q (f u.val)) = _
  exact map_add _ _ _

theorem projectiveTensorProjector_mul (p q : E →L[ℝ] E) (x : ProjectiveTestPlane V) :
    projectiveTensorProjector (p*q) x = projectiveTensorProjector p x * projectiveTensorProjector q x := by
  induction x using Quotient.inductionOn with | _ u =>
  apply ContinuousLinearMap.ext
  intro f
  change tautologicalEmbed u.val (p (q (f u.val))) =
    tautologicalEmbed u.val (p (tautologicalEmbed u.val (q (f u.val)) u.val))
  rw [tautologicalEmbed_unit]

theorem projectiveTensorProjector_zero (x : ProjectiveTestPlane V) :
    projectiveTensorProjector (0 : E →L[ℝ] E) x = 0 := by
  induction x using Quotient.inductionOn with | _ u =>
  apply ContinuousLinearMap.ext
  intro f
  change tautologicalEmbed u.val (0 : E) = 0
  exact map_zero _

/-- The right small and large twisted projections are complementary inside the
full tautological projection. Its ambient Hom space can have larger dimension. -/
theorem projectiveTensorProjector_split (p : E →L[ℝ] E) (hp : IsIdempotentElem p)
    (x : ProjectiveTestPlane V) :
    let a := projectiveTensorProjector p x
    let b := projectiveTensorProjector (1-p) x
    a + b = projectiveTensorProjector 1 x ∧ a*b = 0 ∧ b*a = 0 := by
  change projectiveTensorProjector p x + projectiveTensorProjector (1-p) x = _ ∧
    projectiveTensorProjector p x * projectiveTensorProjector (1-p) x = _ ∧
    projectiveTensorProjector (1-p) x * projectiveTensorProjector p x = _
  rw [← projectiveTensorProjector_add, ← projectiveTensorProjector_mul, ← projectiveTensorProjector_mul]
  have haa : p * p = p := hp
  simp [mul_sub, sub_mul, haa, projectiveTensorProjector_zero]

#print axioms projectiveTensorProjector_split

end CriticalEmbedding.SignedPencils.P02

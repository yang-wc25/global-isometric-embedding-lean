import CriticalEmbedding.Foundations.Phase1.MetricProjection

/-!
# Physical row coefficients without changing the source metric topology

TeX 1927--1931 reads derivatives of every local continuation in the actual
kernel. The coefficient is the unique covector descending through the actual
row. The chosen metric supplies its right inverse, but uniqueness makes the
result independent of that auxiliary right inverse. No identification of the
source's original norm with the chosen Riemannian metric is needed. Values
may lie in any real normed vector space, including complex-valued readings.
-/

noncomputable section
open Filter
open scoped Topology

namespace CriticalEmbedding.Phase1

variable {V W Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The row coefficient computed using the actual metric right inverse. -/
def metricRowCoefficient (H : V ≃L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] W)
    (l : V →L[ℝ] Z) : W →L[ℝ] Z := l.comp (metricRowRightInverse H B)

/-- If the reading vanishes on the actual kernel, it descends through the row. -/
theorem metricRowCoefficient_comp (H : V ≃L[ℝ] StrongDual ℝ V)
    (hH : ∀ v : V, v ≠ 0 → 0 < H v v) (B : V →L[ℝ] W)
    (hB : Function.Surjective B) (l : V →L[ℝ] Z)
    (hl : ∀ v ∈ B.ker, l v = 0) : (metricRowCoefficient H B l).comp B = l := by
  ext v
  have hv : v - metricRowRightInverse H B (B v) ∈ B.ker := by
    change B (v - metricRowRightInverse H B (B v)) = 0
    rw [map_sub, metricRowRightInverse_rightInverse H hH B hB (B v), sub_self]
  have hz := hl _ hv
  rw [map_sub] at hz
  exact (sub_eq_zero.mp hz).symm

/-- The true row coefficient is unique, not just an arbitrary extension of
the reading from a selected complement. -/
theorem existsUnique_metricRowCoefficient (H : V ≃L[ℝ] StrongDual ℝ V)
    (hH : ∀ v : V, v ≠ 0 → 0 < H v v) (B : V →L[ℝ] W)
    (hB : Function.Surjective B) (l : V →L[ℝ] Z)
    (hl : ∀ v ∈ B.ker, l v = 0) : ∃! e : W →L[ℝ] Z, e.comp B = l := by
  have hc := metricRowCoefficient_comp H hH B hB l hl
  refine ⟨metricRowCoefficient H B l, hc, ?_⟩
  intro e he
  ext w
  obtain ⟨v, rfl⟩ := hB w
  have h₁ := congrArg (fun T : V →L[ℝ] Z => T v) he
  have h₂ := congrArg (fun T : V →L[ℝ] Z => T v) hc
  exact h₁.trans h₂.symm

/-- For a genuine annihilator of the kernel, changing the auxiliary positive
metric leaves the row coefficient unchanged. -/
theorem metricRowCoefficient_independent
    (H H' : V ≃L[ℝ] StrongDual ℝ V)
    (hH : ∀ v : V, v ≠ 0 → 0 < H v v)
    (hH' : ∀ v : V, v ≠ 0 → 0 < H' v v)
    (B : V →L[ℝ] W) (hB : Function.Surjective B)
    (l : V →L[ℝ] Z) (hl : ∀ v ∈ B.ker, l v = 0) :
    metricRowCoefficient H B l = metricRowCoefficient H' B l := by
  ext w
  obtain ⟨v, rfl⟩ := hB w
  have h₁ := congrArg (fun T : V →L[ℝ] Z => T v) (metricRowCoefficient_comp H hH B hB l hl)
  have h₂ := congrArg (fun T : V →L[ℝ] Z => T v) (metricRowCoefficient_comp H' hH' B hB l hl)
  exact h₁.trans h₂.symm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every local section of the moving kernel gives the same material row
reading. The coefficient may be complex-valued, viewed as a real linear map. -/
theorem kernel_section_covector_reading
    (B : X → V →L[ℝ] W) (Q : X → V) {x : X}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q x)
    (hzero : (fun y => B y (Q y)) =ᶠ[𝓝 x] fun _ => 0)
    (e : W →L[ℝ] Z) (l : V →L[ℝ] Z) (he : e.comp (B x) = l) (k : X) :
    -l (fderiv ℝ Q x k) = e (fderiv ℝ B x k (Q x)) := by
  have h := congrArg (fun T : X →L[ℝ] W => T k) (fderiv_clm_apply hB hQ)
  change (fderiv ℝ (fun y => B y (Q y)) x) k =
    B x (fderiv ℝ Q x k) + fderiv ℝ B x k (Q x) at h
  rw [hzero.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply] at h
  have hd := eq_neg_of_add_eq_zero_left h.symm
  have heval := congrArg (fun T : V →L[ℝ] Z => T (fderiv ℝ Q x k)) he
  change e (B x (fderiv ℝ Q x k)) = l (fderiv ℝ Q x k) at heval
  rw [← heval, hd, map_neg, neg_neg]

/-- The coefficient computed with the same prescribed metric reads every
local true-kernel continuation, without a global frame or a Hilbert norm on V. -/
theorem metricRowCoefficient_kernel_section_reading
    (B : X → V →L[ℝ] W) (Q : X → V) {x : X}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q x)
    (hzero : (fun y => B y (Q y)) =ᶠ[𝓝 x] fun _ => 0)
    (H : V ≃L[ℝ] StrongDual ℝ V) (hH : ∀ v : V, v ≠ 0 → 0 < H v v)
    (hs : Function.Surjective (B x)) (l : V →L[ℝ] Z)
    (hl : ∀ v ∈ (B x).ker, l v = 0) (k : X) :
    -l (fderiv ℝ Q x k) = metricRowCoefficient H (B x) l (fderiv ℝ B x k (Q x)) :=
  kernel_section_covector_reading B Q hB hQ hzero _ l
    (metricRowCoefficient_comp H hH (B x) hs l hl) k

end CriticalEmbedding.Phase1

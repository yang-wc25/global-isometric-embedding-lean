import CriticalEmbedding.Foundations.Phase1.ProjectionInterfaces
import GlobalEmbedding.Paper.FreeGramRightInverse
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! The physical stress projection in TeX 1939, in fixed Hilbert coordinates.
The row map may vary. The kernel vector belongs to the kernel at the single
base point where the derivative is evaluated. -/

noncomputable section
open scoped ContDiff Topology
open Filter GlobalEmbedding.Paper

namespace CriticalEmbedding.Phase1

private theorem fderiv_comp_apply_apply
    {X A C D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X}
    {f : X → C →L[ℝ] D} {g : X → A →L[ℝ] C}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : X) (v : A) :
    ((fderiv ℝ (fun y ↦ (f y).comp (g y)) x) k) v =
      f x (((fderiv ℝ g x) k) v) + ((fderiv ℝ f x) k) (g x v) := by
  rw [fderiv_clm_comp hf hg]
  rfl

/-- Derivative of a moving kernel projection in a fixed coordinate chart.
The identities BP = 0 and P² = P are required only near the base point.
The splitting Id − P = RB is required only at the base point. The operator
`R` and the inner product used to choose a projection may vary elsewhere. -/
theorem fderiv_projection_apply_of_local_splitting
    {X S W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (P : X → S →L[ℝ] S) (B : X → S →L[ℝ] W) (R : W →L[ℝ] S) {x : X}
    (hdP : DifferentiableAt ℝ P x) (hdB : DifferentiableAt ℝ B x)
    (hId : (fun y ↦ (P y).comp (P y)) =ᶠ[𝓝 x] P)
    (hKer : (fun y ↦ (B y).comp (P y)) =ᶠ[𝓝 x] fun _ ↦ (0 : S →L[ℝ] W))
    (hSplit : P x = ContinuousLinearMap.id ℝ S - R.comp (B x))
    (k : X) (Q : S) (hQ : Q ∈ (B x).ker) :
    ((fderiv ℝ P x) k) Q = -R (((fderiv ℝ B x) k) Q) := by
  have hQzero : B x Q = 0 := hQ
  have hPQ : P x Q = Q := by
    rw [hSplit]
    simp [hQzero]
  let d : S := ((fderiv ℝ P x) k) Q
  have hPd : P x d = 0 := by
    have h := fderiv_comp_apply_apply hdP hdP k Q
    rw [hId.fderiv_eq, hPQ] at h
    change d = P x d + d at h
    exact add_right_cancel (h.symm.trans (zero_add d).symm)
  have hBd : B x d = -((fderiv ℝ B x) k) Q := by
    have h := fderiv_comp_apply_apply hdB hdP k Q
    rw [hKer.fderiv_eq, hPQ] at h
    simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hGram : P x d = d - R (B x d) :=
    congrArg (fun A : S →L[ℝ] S ↦ A d) hSplit
  rw [hPd, hBd, map_neg, sub_neg_eq_add] at hGram
  exact eq_neg_of_add_eq_zero_left hGram.symm

/-- The derivative of the transported projector includes the derivative of the
fiber-coordinate change. The intertwining equation is needed on the overlap
near the base point. Only the value of the source projector on `Q` is fixed. -/
theorem fderiv_projection_change_of_coordinates
    {X S V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : X → S →L[ℝ] S} {P' : X → V →L[ℝ] V} {T : X → S →L[ℝ] V} {x : X}
    (hP : DifferentiableAt ℝ P x) (hP' : DifferentiableAt ℝ P' x)
    (hT : DifferentiableAt ℝ T x)
    (hcomm : (fun y ↦ (P' y).comp (T y)) =ᶠ[𝓝 x] fun y ↦ (T y).comp (P y))
    (k : X) (Q : S) (hQ : P x Q = Q) :
    ((fderiv ℝ P' x) k) (T x Q) =
      T x (((fderiv ℝ P x) k) Q) +
        (((fderiv ℝ T x) k) Q - P' x (((fderiv ℝ T x) k) Q)) := by
  have h := congrArg (fun A : X →L[ℝ] S →L[ℝ] V ↦ (A k) Q) (hcomm.fderiv_eq (𝕜 := ℝ))
  change ((fderiv ℝ (fun y ↦ (P' y).comp (T y)) x) k) Q =
    ((fderiv ℝ (fun y ↦ (T y).comp (P y)) x) k) Q at h
  rw [fderiv_comp_apply_apply hP' hT, fderiv_comp_apply_apply hT hP, hQ] at h
  rw [← add_sub_assoc]
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)

/-- TeX 1931. The derivative of a change of row coordinates multiplies B(x)Q,
so it drops out when the vector belongs to the row kernel at the base point. -/
theorem fderiv_row_change_apply_of_mem
    {X S W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : X → S →L[ℝ] W) (C : X → W →L[ℝ] Y)
    {x : X} (hB : DifferentiableAt ℝ B x) (hC : DifferentiableAt ℝ C x)
    (k : X) (Q : S) (hQ : Q ∈ (B x).ker) :
    ((fderiv ℝ (fun y ↦ (C y).comp (B y)) x) k) Q = C x (((fderiv ℝ B x) k) Q) := by
  have hQzero : B x Q = 0 := hQ
  simpa only [hQzero, map_zero, add_zero] using fderiv_comp_apply_apply hC hB k Q

variable {X S W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- TeX 1927–1931. Read the derivative of any actual local kernel section
against a covariant tensor represented by an adjoint row coefficient. The
result depends on the section only through its value at the base point. -/
theorem adjoint_pairing_fderiv_of_kernel_section
    (B : X → S →L[ℝ] W) (Q : X → S) {x : X}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q x)
    (hzero : (fun y ↦ B y (Q y)) =ᶠ[𝓝 x] fun _ ↦ (0 : W)) (k : X) (e : W) :
    -inner ℝ ((B x).adjoint e) ((fderiv ℝ Q x) k) =
      inner ℝ e (((fderiv ℝ B x) k) (Q x)) := by
  have h := congrArg (fun T : X →L[ℝ] W ↦ T k) (fderiv_clm_apply hB hQ)
  change (fderiv ℝ (fun y ↦ B y (Q y)) x) k =
    B x ((fderiv ℝ Q x) k) + ((fderiv ℝ B x) k) (Q x) at h
  rw [hzero.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply] at h
  have hd := eq_neg_of_add_eq_zero_left h.symm
  rw [ContinuousLinearMap.adjoint_inner_left, hd, inner_neg_right, neg_neg]

/-- On an onto row map the upstream Gram reconstruction of its adjoint is a right inverse. -/
theorem row_gram_right_inverse (B : S →L[ℝ] W) (hB : Function.Surjective B) :
    B.comp (freeGramRightInverse B.adjoint) = ContinuousLinearMap.id ℝ W := by
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    freeGramRightInverse_spec B.adjoint (supportedKernel_adjoint_injective B hB)

/-- TeX 1939. Differentiate the orthogonal projection onto the moving kernel
in direction `k` at a vector `Q` in the kernel at `x`. The right inverse
on the right is the actual Gram operator B* (B B*)⁻¹. -/
theorem fderiv_kernel_starProjection_apply_of_mem
    {s : Set X} (hs : IsOpen s) (B : X → S →L[ℝ] W)
    (hB : ContDiffOn ℝ 1 B s) (honto : ∀ y ∈ s, Function.Surjective (B y))
    {x : X} (hx : x ∈ s) (k : X) (Q : S) (hQ : Q ∈ (B x).ker) :
    ((fderiv ℝ (fun y ↦ (B y).ker.starProjection) x) k) Q =
      -freeGramRightInverse (B x).adjoint (((fderiv ℝ B x) k) Q) := by
  let P := fun y ↦ (B y).ker.starProjection
  have hdB : DifferentiableAt ℝ B x :=
    (hB.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
  have hdP : DifferentiableAt ℝ P x :=
    ((contDiffOn_kernel_starProjection B hB honto).contDiffAt
      (hs.mem_nhds hx)).differentiableAt (by simp)
  refine fderiv_projection_apply_of_local_splitting P B
    (freeGramRightInverse (B x).adjoint) hdP hdB ?_ ?_ ?_ k Q hQ
  · apply Filter.Eventually.of_forall
    intro y
    ext v
    exact Submodule.starProjection_eq_self_iff.mpr ((B y).ker.starProjection_apply_mem v)
  · apply Filter.Eventually.of_forall
    intro y
    ext v
    exact (B y).ker.starProjection_apply_mem v
  · simpa only [P, freeGramRightInverse, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc] using supportedKernel_projection_gram (B x) (honto x hx)

end CriticalEmbedding.Phase1

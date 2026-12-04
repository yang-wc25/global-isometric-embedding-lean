import CriticalEmbedding.Foundations.Phase1.ProjectionDerivative
import GlobalEmbedding.Paper.ContractionCovectorFamily
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! TeX 1927–1939. The same row coefficient reads every continuation of a
kernel stress. Differentiation in new material coordinates retains the second
derivative of the coordinate map, both for a phase and for an actual symmetric
tensor contracted against the marked covectors. -/

noncomputable section
open Filter GlobalEmbedding.Paper
open scoped ContDiff Topology TensorProduct

namespace CriticalEmbedding.Phase1

/-- The actual adjoint gives a unique coefficient for each element of the kernel
complement. The coefficient reads all derivatives of all local kernel sections. -/
theorem existsUnique_kernel_section_row_coefficient
    {S W X : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → S →L[ℝ] W) {x : X} (hB : DifferentiableAt ℝ B x)
    (honto : Function.Surjective (B x)) (z : (B x).kerᗮ) :
    ∃! e : W, (B x).adjoint e = (z : S) ∧
      ∀ Q : X → S, DifferentiableAt ℝ Q x →
        ((fun y ↦ B y (Q y)) =ᶠ[𝓝 x] fun _ ↦ (0 : W)) →
        ∀ k : X, -inner ℝ (z : S) ((fderiv ℝ Q x) k) =
          inner ℝ e (((fderiv ℝ B x) k) (Q x)) := by
  let e := (supportedRankKernelAdjointEquiv (B x) honto).symm z
  have he : (B x).adjoint e = z := supportedRankKernelAdjointEquiv_symm_spec _ _ _
  refine ⟨e, ⟨he, ?_⟩, ?_⟩
  · intro Q hQ hzero k
    simpa only [he] using adjoint_pairing_fderiv_of_kernel_section B Q hB hQ hzero k e
  · intro w hw
    exact supportedKernel_adjoint_injective _ honto (hw.1.trans he.symm)

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The full phase Hessian change of coordinates. The first derivative of the phase
acts on the actual second derivative of the material coordinate map. This also
applies to complex phases as functions of real coordinates. -/
theorem phase_hessian_change_of_coordinates (p : E → F) (φ : V → E) (x : V)
    (hp : ContDiffAt ℝ 2 p (φ x)) (hφ : ContDiffAt ℝ 2 φ x) (k v : V) :
    fderiv ℝ (fderiv ℝ (p ∘ φ)) x k v =
      fderiv ℝ (fderiv ℝ p) (φ x) (fderiv ℝ φ x k) (fderiv ℝ φ x v) +
        fderiv ℝ p (φ x) (fderiv ℝ (fderiv ℝ φ) x k v) := by
  have hdφ := hφ.differentiableAt (by norm_num)
  have hL := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDp := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hchain : fderiv ℝ (p ∘ φ) =ᶠ[𝓝 x] fun y ↦ (fderiv ℝ p (φ y)).comp (fderiv ℝ φ y) := by
    filter_upwards [hφ.eventually (by norm_num),
      hφ.continuousAt.eventually (hp.eventually (by norm_num))] with y hy hp'
    exact fderiv_comp y (hp'.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  rw [hchain.fderiv_eq, fderiv_clm_comp (c := fun y ↦ fderiv ℝ p (φ y)) (hDp.comp x hdφ) hL,
    fderiv_fun_comp x hDp hdφ]
  exact add_comm _ _

private theorem fderiv_eval_apply {T U Z : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {A : T → U →L[ℝ] Z} {u : T → U} {x : T}
    (hA : DifferentiableAt ℝ A x) (hu : DifferentiableAt ℝ u x) (k : T) :
    fderiv ℝ (fun t ↦ A t (u t)) x k =
      A x (fderiv ℝ u x k) + ((fderiv ℝ A x) k) (u x) :=
  congrArg (fun L : T →L[ℝ] Z ↦ L k) (fderiv_clm_apply hA hu)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]

/-- Evaluation of two covectors on the quotient stress tensor is symmetric. -/
theorem contractionKernelCovectorEval_symmetric (q : SymmetricSquare V) (a b : StrongDual ℝ V) :
    a (contractionKernelCovectorEval q b) = b (contractionKernelCovectorEval q a) := by
  have h : a.toLinearMap.comp (contractionKernelQuotientMap b.toLinearMap) =
      b.toLinearMap.comp (contractionKernelQuotientMap a.toLinearMap) := by
    apply (symmetricSquareRelations V).linearMap_qext
    apply TensorProduct.ext'
    intro v w
    change a (contractionKernelQuotientMap b.toLinearMap (symmetricSquareProduct V v w)) =
      b (contractionKernelQuotientMap a.toLinearMap (symmetricSquareProduct V v w))
    simp only [contractionKernelQuotientMap_product, map_smul, map_add, smul_eq_mul]
    change (1 / 2 : ℝ) * (b v * a w + b w * a v) = (1 / 2 : ℝ) * (a v * b w + a w * b v)
    ring
  exact LinearMap.congr_fun h q

/-- The covector from differentiating an actual contravariant symmetric stress
has the second-derivative correction in TeX 1939. The neighboring tensors
are related by the symmetric square of the true derivative of the material
coordinate map. The null direction is required only at the marked point. -/
theorem stress_reading_change_of_coordinates
    (φ : V → E) (q : E → SymmetricSquare E) (q' : V → SymmetricSquare V) {x : V}
    (hφ : ContDiffAt ℝ 2 φ x)
    (hq : DifferentiableAt ℝ (fun z ↦ contractionKernelCovectorEval (q z)) (φ x))
    (hq' : DifferentiableAt ℝ (fun z ↦ contractionKernelCovectorEval (q' z)) x)
    (hchange : (fun z ↦ q (φ z)) =ᶠ[𝓝 x]
      fun z ↦ symmetricSquareLinearMap (fderiv ℝ φ z).toLinearMap (q' z))
    (ξ b : StrongDual ℝ E) (hnull : contractionKernelCovectorEval (q' x) (ξ.comp (fderiv ℝ φ x)) = 0)
    (k : V) :
    -(ξ.comp (fderiv ℝ φ x))
        (((fderiv ℝ (fun z ↦ contractionKernelCovectorEval (q' z)) x) k) (b.comp (fderiv ℝ φ x))) =
      -ξ (((fderiv ℝ (fun z ↦ contractionKernelCovectorEval (q z)) (φ x)) (fderiv ℝ φ x k)) b) +
        ξ (fderiv ℝ (fderiv ℝ φ) x k (contractionKernelCovectorEval (q' x) (b.comp (fderiv ℝ φ x)))) := by
  let Q := fun z ↦ contractionKernelCovectorEval (q z)
  let Q' := fun z ↦ contractionKernelCovectorEval (q' z)
  let L := fderiv ℝ φ
  let β := fun z ↦ b.comp (L z)
  let v := fun z ↦ Q' z (β z)
  have hdφ := hφ.differentiableAt (by norm_num)
  have hL : DifferentiableAt ℝ L x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hβ : DifferentiableAt ℝ β x := (differentiableAt_const b).clm_comp hL
  have hv : DifferentiableAt ℝ v x := hq'.clm_apply hβ
  have hn : (fun z ↦ Q (φ z) b) =ᶠ[𝓝 x] fun z ↦ L z (v z) := by
    filter_upwards [hchange] with z hz
    change contractionKernelCovectorEval (q (φ z)) b = _
    rw [hz]
    exact (contractionKernelQuotientMap_naturality_apply (L z).toLinearMap b.toLinearMap (q' z)).symm
  have hQ : DifferentiableAt ℝ Q (φ x) := hq
  have hQφ : DifferentiableAt ℝ (fun z ↦ Q (φ z)) x :=
    DifferentiableAt.comp (g := Q) (f := φ) x hQ hdφ
  have hleft : fderiv ℝ (fun z ↦ Q (φ z) b) x k =
      ((fderiv ℝ Q (φ x)) (L x k)) b := by
    rw [fderiv_eval_apply hQφ (differentiableAt_const b),
      fderiv_const_apply, zero_apply, map_zero, zero_add, fderiv_fun_comp (g := Q) (f := φ) x hQ hdφ]
    rfl
  have hright : fderiv ℝ (fun z ↦ L z (v z)) x k =
      L x (Q' x (fderiv ℝ β x k)) + L x (((fderiv ℝ Q' x) k) (β x)) +
        ((fderiv ℝ L x) k) (v x) := by
    rw [fderiv_eval_apply hL hv]
    change L x (fderiv ℝ (fun z ↦ Q' z (β z)) x k) + _ = _
    rw [fderiv_eval_apply hq' hβ, map_add]
  have hs := congrArg ξ (hleft.symm.trans
    ((congrArg (fun A : V →L[ℝ] E ↦ A k) (hn.fderiv_eq (𝕜 := ℝ))).trans hright))
  have hdrop : ξ (L x (Q' x (fderiv ℝ β x k))) = 0 := by
    change (ξ.comp (L x)) (contractionKernelCovectorEval (q' x) (fderiv ℝ β x k)) = 0
    rw [contractionKernelCovectorEval_symmetric, hnull, map_zero]
  simp only [map_add, hdrop, zero_add] at hs
  change -ξ (L x (((fderiv ℝ Q' x) k) (β x))) =
    -ξ (((fderiv ℝ Q (φ x)) (L x k)) b) + ξ (((fderiv ℝ L x) k) (v x))
  linarith only [hs]

end CriticalEmbedding.Phase1

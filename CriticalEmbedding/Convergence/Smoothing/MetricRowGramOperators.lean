import CriticalEmbedding.Foundations.Phase1.KernelUniform
import CriticalEmbedding.Foundations.Phase1.CovectorReading

/-! The actual row operators at an invertible Gram, without a positivity hypothesis. -/

noncomputable section

open scoped ContDiff

namespace CriticalEmbedding.Phase1

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The canonical residual lies in the row kernel whenever its actual Gram is invertible. -/
theorem metricKernelProjection_mem_of_gram (A : V ≃L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] W)
    (inv : (metricRowGram A B).IsInvertible) (v : V) :
    metricKernelProjection A B v ∈ B.ker := by
  change B (v - A.symm (metricRowTranspose B ((metricRowGram A B).inverse (B v)))) = 0
  rw [map_sub]
  change B v - (metricRowGram A B) ((metricRowGram A B).inverse (B v)) = 0
  rw [inv.self_apply_inverse, sub_self]

/-- The original coefficient is the unique descended reading at an invertible Gram. -/
theorem metricRowCoefficient_comp_iff_of_gram {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : V ≃L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] W)
    (inv : (metricRowGram A B).IsInvertible) (d : V →L[ℝ] Z)
    (null : ∀ q ∈ B.ker, d q = 0) (reader : W →L[ℝ] Z) :
    reader.comp B = d ↔ reader = metricRowCoefficient A B d := by
  have right : Function.RightInverse (metricRowRightInverse A B) B :=
    fun w => inv.self_apply_inverse w
  constructor
  · intro same
    ext w
    have h := DFunLike.congr_fun same (metricRowRightInverse A B w)
    change reader (B (metricRowRightInverse A B w)) = d (metricRowRightInverse A B w) at h
    rw [right w] at h
    exact h
  · rintro rfl
    ext q
    have member : q - metricRowRightInverse A B (B q) ∈ B.ker := by
      change B (q - metricRowRightInverse A B (B q)) = 0
      rw [map_sub, right (B q), sub_self]
    have zero := null _ member
    rw [map_sub] at zero
    exact (sub_eq_zero.mp zero).symm

/-- The actual Gram inverse and residual commute with simultaneous changes
of stress and output coordinates. The total inverse formula also covers
singular rows, so only the full metric and row identities are required. -/
theorem metricRowOperators_transport {V₂ W₂ : Type*}
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    (A : V ≃L[ℝ] StrongDual ℝ V) (A₂ : V₂ ≃L[ℝ] StrongDual ℝ V₂)
    (B : V →L[ℝ] W) (B₂ : V₂ →L[ℝ] W₂)
    (source : V ≃L[ℝ] V₂) (output : W ≃L[ℝ] W₂)
    (energy : ∀ v w, A₂ (source v) (source w) = A v w)
    (rows : ∀ v, B₂ (source v) = output (B v)) :
    (metricRowRightInverse A₂ B₂).comp output.toContinuousLinearMap =
        source.toContinuousLinearMap.comp (metricRowRightInverse A B) ∧
      (metricKernelProjection A₂ B₂).comp source.toContinuousLinearMap =
        source.toContinuousLinearMap.comp (metricKernelProjection A B) := by
  let D : StrongDual ℝ W₂ ≃L[ℝ] StrongDual ℝ W :=
    output.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have lift (d : StrongDual ℝ W₂) :
      A₂.symm (metricRowTranspose B₂ d) = source (A.symm (metricRowTranspose B (D d))) := by
    apply A₂.injective
    rw [A₂.apply_symm_apply]
    ext q
    obtain ⟨v, rfl⟩ := source.surjective q
    rw [energy, A.apply_symm_apply]
    change d (B₂ (source v)) = d (output (B v))
    rw [rows]
  have gram : metricRowGram A₂ B₂ =
      output.toContinuousLinearMap.comp ((metricRowGram A B).comp D.toContinuousLinearMap) := by
    ext d
    change B₂ (A₂.symm (metricRowTranspose B₂ d)) =
      output (B (A.symm (metricRowTranspose B (D d))))
    rw [lift, rows]
  have inv (w : W) : (metricRowGram A₂ B₂).inverse (output w) =
      D.symm ((metricRowGram A B).inverse w) := by
    rw [gram, ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv]
    change D.symm ((metricRowGram A B).inverse (output.symm (output w))) = _
    rw [output.symm_apply_apply]
  have ri (w : W) : metricRowRightInverse A₂ B₂ (output w) =
      source (metricRowRightInverse A B w) := by
    change A₂.symm (metricRowTranspose B₂ ((metricRowGram A₂ B₂).inverse (output w))) =
      source (A.symm (metricRowTranspose B ((metricRowGram A B).inverse w)))
    rw [inv, lift, D.apply_symm_apply]
  constructor
  · exact ContinuousLinearMap.ext ri
  · ext v
    change source v - metricRowRightInverse A₂ B₂ (B₂ (source v)) =
      source (v - metricRowRightInverse A B (B v))
    rw [rows, ri, map_sub]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace V] [FiniteDimensional ℝ W]

/-- Smoothness of the actual right inverse needs invertibility only at the base point. -/
theorem contDiffAt_metricRowRightInverse_of_gram {k : ℕ∞ω} {x : X}
    (A : X → V ≃L[ℝ] StrongDual ℝ V) (B : X → V →L[ℝ] W)
    (hA : ContDiffAt ℝ k (fun y => (A y).toContinuousLinearMap) x)
    (hB : ContDiffAt ℝ k B x) (inv : (metricRowGram (A x) (B x)).IsInvertible) :
    ContDiffAt ℝ k (fun y => metricRowRightInverse (A y) (B y)) x := by
  have hS : ContDiffAt ℝ k (fun y => (A y).symm.toContinuousLinearMap) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
      ((contDiffAt_map_inverse (n := k) (A x)).comp x hA)
  have hT : ContDiffAt ℝ k (fun y => metricRowTranspose (B y)) x :=
    contDiff_metricRowTranspose.contDiffAt.comp x hB
  have hG : ContDiffAt ℝ k (fun y => metricRowGram (A y) (B y)) x :=
    hB.clm_comp (hS.clm_comp hT)
  have hI : ContDiffAt ℝ k (fun y => (metricRowGram (A y) (B y)).inverse) x :=
    (inv.contDiffAt_map_inverse (n := k)).comp x hG
  exact hS.clm_comp (hT.clm_comp hI)

/-- On a kernel vector the derivative of the right inverse drops out of the projection jet. -/
theorem fderiv_metricKernelProjection_apply_of_mem_of_gram {x : X}
    (A : X → V ≃L[ℝ] StrongDual ℝ V) (B : X → V →L[ℝ] W)
    (hA : ContDiffAt ℝ 1 (fun y => (A y).toContinuousLinearMap) x)
    (hB : ContDiffAt ℝ 1 B x) (inv : (metricRowGram (A x) (B x)).IsInvertible)
    (k : X) (q : V) (hq : q ∈ (B x).ker) :
    fderiv ℝ (fun y => metricKernelProjection (A y) (B y)) x k q =
      -metricRowRightInverse (A x) (B x) (fderiv ℝ B x k q) := by
  let R := fun y => metricRowRightInverse (A y) (B y)
  have hdR : DifferentiableAt ℝ R x :=
    (contDiffAt_metricRowRightInverse_of_gram A B hA hB inv).differentiableAt_one
  change fderiv ℝ (fun y => ContinuousLinearMap.id ℝ V - (R y).comp (B y)) x k q = _
  rw [fderiv_const_sub]
  exact congrArg (fun v : V => -v)
    (fderiv_row_change_apply_of_mem B R hB.differentiableAt_one hdR k q hq)

#print axioms metricRowOperators_transport
#print axioms metricKernelProjection_mem_of_gram
#print axioms metricRowCoefficient_comp_iff_of_gram
#print axioms contDiffAt_metricRowRightInverse_of_gram
#print axioms fderiv_metricKernelProjection_apply_of_mem_of_gram

end CriticalEmbedding.Phase1

end

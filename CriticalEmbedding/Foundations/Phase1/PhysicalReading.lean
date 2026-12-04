import CriticalEmbedding.Foundations.Phase1.ProjectionGeometry

/-! TeX 1927–1931. In coordinates for the stress fiber, the genuine mixed
contraction with the two covectors determines the normal row coefficient.
Its differentiated reading is independent of how the marked stress is
continued in the kernel. -/

noncomputable section
open Filter GlobalEmbedding.Paper
open scoped Topology

namespace CriticalEmbedding.Phase1

variable {X S V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- In stress coordinates, contraction into the vector representation is a
continuous linear operation, so differentiating commutes with this operation. -/
theorem hasFDerivAt_stress_contraction (j : S ≃ₗ[ℝ] SymmetricSquare V) (Q : X → S)
    {x : X} (hQ : DifferentiableAt ℝ Q x) :
    HasFDerivAt (fun y ↦ contractionKernelCovectorEval (j (Q y)))
      (((contractionKernelCovectorOperator j.toLinearMap).flip).comp (fderiv ℝ Q x)) x := by
  let A := (contractionKernelCovectorOperator j.toLinearMap).flip
  have h : (fun y ↦ contractionKernelCovectorEval (j (Q y))) = (A ∘ Q) := by
    funext y
    ext b
    rfl
  rw [h]
  have hA : HasFDerivAt (⇑A) A (Q x) :=
    ContinuousLinearMap.hasFDerivAt (E := S) (F := StrongDual ℝ V →L[ℝ] V) (x := Q x) A
  exact HasFDerivAt.comp (g := A) (g' := A) (f := Q) x hA hQ.hasFDerivAt

/-- The actual contracted derivative, evaluated at an arbitrary covector. -/
theorem fderiv_stress_contraction_apply (j : S ≃ₗ[ℝ] SymmetricSquare V) (Q : X → S)
    {x : X} (hQ : DifferentiableAt ℝ Q x) (k : X) (b : StrongDual ℝ V) :
    ((fderiv ℝ (fun y ↦ contractionKernelCovectorEval (j (Q y))) x) k) b =
      contractionKernelCovectorEval (j (fderiv ℝ Q x k)) b := by
  rw [(hasFDerivAt_stress_contraction j Q hQ).fderiv]
  rfl

section Row

variable {T W : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The marked real pencil from TeX 1575. It maps a covector b to the
functional on the actual row kernel which reads the symmetric tensor at ξ,b. -/
def mixedStressPencil (j : T ≃ₗ[ℝ] SymmetricSquare V) (B : T →L[ℝ] W) (ξ : StrongDual ℝ V) :
    StrongDual ℝ V →L[ℝ] StrongDual ℝ B.ker :=
  ((ContinuousLinearMap.compL ℝ B.ker V ℝ) ξ).comp
    (contractionKernelCovectorOperator (j.toLinearMap.comp B.ker.subtype))

@[simp] theorem mixedStressPencil_apply (j : T ≃ₗ[ℝ] SymmetricSquare V) (B : T →L[ℝ] W)
    (ξ b : StrongDual ℝ V) (t : B.ker) :
    mixedStressPencil j B ξ b t = ξ (contractionKernelCovectorEval (j (t : T)) b) := rfl

/-- The literal right kernel of the pencil records exactly the mixed readings
annihilating all stresses in the given shape kernel. -/
theorem mem_mixedStressPencil_ker_iff (j : T ≃ₗ[ℝ] SymmetricSquare V) (B : T →L[ℝ] W)
    (ξ b : StrongDual ℝ V) :
    b ∈ (mixedStressPencil j B ξ).ker ↔ ∀ t ∈ B.ker, ξ (contractionKernelCovectorEval (j t) b) = 0 := by
  constructor
  · intro hb t ht
    exact congrArg (fun a : StrongDual ℝ B.ker ↦ a ⟨t, ht⟩) (show mixedStressPencil j B ξ b = 0 from hb)
  · intro h
    change mixedStressPencil j B ξ b = 0
    ext t
    exact h t t.property

/-- If the actual mixed reading with ξ and b vanishes on the marked kernel,
there is exactly one row coefficient representing it. The same coefficient
reads the directional derivative for every local kernel section. The model
identification may be any linear stress chart. -/
theorem existsUnique_mixed_stress_row_coefficient
    (j : T ≃ₗ[ℝ] SymmetricSquare V) (B : X → T →L[ℝ] W) {x : X}
    (hB : DifferentiableAt ℝ B x) (honto : Function.Surjective (B x))
    (ξ b : StrongDual ℝ V)
    (hb : b ∈ (mixedStressPencil j (B x) ξ).ker) :
    ∃! e : W,
      (∀ t : T, inner ℝ e (B x t) = ξ (contractionKernelCovectorEval (j t) b)) ∧
      ∀ Q : X → T, DifferentiableAt ℝ Q x →
        ((fun y ↦ B y (Q y)) =ᶠ[𝓝 x] fun _ ↦ (0 : W)) → ∀ k : X,
        -ξ (((fderiv ℝ (fun y ↦ contractionKernelCovectorEval (j (Q y))) x) k) b) =
          inner ℝ e (((fderiv ℝ B x) k) (Q x)) := by
  have hann := (mem_mixedStressPencil_ker_iff j (B x) ξ b).mp hb
  let a : StrongDual ℝ T := ξ.comp ((contractionKernelCovectorOperator j.toLinearMap) b)
  let χ := (InnerProductSpace.toDual ℝ T).symm a
  have hχ (t : T) : inner ℝ χ t = ξ (contractionKernelCovectorEval (j t) b) :=
    InnerProductSpace.toDual_symm_apply
  have hz : χ ∈ (B x).kerᗮ := ((B x).ker.mem_orthogonal' χ).mpr
    fun t ht ↦ (hχ t).trans (hann t ht)
  obtain ⟨e, he, _⟩ := existsUnique_kernel_section_row_coefficient B hB honto ⟨χ, hz⟩
  have hrepr (t : T) : inner ℝ e (B x t) = ξ (contractionKernelCovectorEval (j t) b) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, he.1]
    exact hχ t
  refine ⟨e, ⟨hrepr, ?_⟩, ?_⟩
  · intro Q hQ hzero k
    rw [fderiv_stress_contraction_apply j Q hQ, ← hχ]
    exact he.2 Q hQ hzero k
  · intro w hw
    apply ext_inner_right ℝ
    intro z
    obtain ⟨t, rfl⟩ := honto z
    exact (hw.1 t).trans (hrepr t).symm

end Row
end CriticalEmbedding.Phase1

import CriticalEmbedding.Foundations.Phase1.BundleKernel
import CriticalEmbedding.Stress.Phase1.FiberInterface

open Set
open scoped ContDiff

namespace CriticalEmbedding.Stress

variable {X S Y Z ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {V : Y → Type*} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℝ (V y)]
  {k : ℕ}

/-- In a material chart, all the original masked rows restrict smoothly to the same
held-kernel coordinates. The ambient inclusion in these coordinates and the fiber
equivalence into the actual held kernel agree on the whole center neighborhood. -/
theorem referenceNormalSpray_exists_smooth_heldKernel_row_coordinates
    (slow : Z → Y) (mark : X → Z)
    (held : (z : Z) → V (slow z) →ₗ[ℝ] (Fin k → ℝ))
    (row : (z : Z) → ι → V (slow z) →ₗ[ℝ] ℝ)
    {O : Set X} (hO : IsOpen O) {x₀ : X} (hx₀ : x₀ ∈ O)
    (s : ∀ x, x ∈ O → V (slow (mark x)) ≃L[ℝ] S)
    (B : X → S →L[ℝ] EuclideanSpace ℝ (Fin k)) (ρ : X → ι → S →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B O) (hρ : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ ρ x i) O)
    (hBh : ∀ x (hx : x ∈ O) v, B x (s x hx v) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm (held (mark x) v))
    (hρh : ∀ x (hx : x ∈ O) i v, ρ x i (s x hx v) = row (mark x) i v)
    (honto : Function.Surjective (held (mark x₀))) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ hU : U ⊆ O,
      ∃ (A : X → (B x₀).ker →L[ℝ] S)
        (eW : ∀ x, x ∈ U → (B x₀).ker ≃L[ℝ] (held (mark x)).ker),
        ContDiffOn ℝ ∞ A U ∧
        (∀ x (hx : x ∈ U) w, s x (hU hx) (eW x hx w : V (slow (mark x))) = A x w) ∧
        (∀ i, ContDiffOn ℝ ∞ (fun x ↦ (ρ x i).comp (A x)) U) ∧
        ∀ x (hx : x ∈ U) i w, (ρ x i) (A x w) =
          Phase1.restrictedRow slow held row (mark x) i (eW x hx w) := by
  classical
  let d := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm
  have hB₀ : Function.Surjective (B x₀) := by
    intro u
    obtain ⟨v, hv⟩ := honto (d.symm u)
    exact ⟨s x₀ hx₀ v, (hBh x₀ hx₀ v).trans ((congrArg d hv).trans (d.apply_symm_apply u))⟩
  obtain ⟨U, hUopen, hxU, hU, A, hA, hchart⟩ :=
    CriticalEmbedding.Phase1.exists_local_kernel_chart B hO hB hx₀ hB₀
  choose φ hφ _hφinv using hchart
  have hactual (x : X) (hx : x ∈ U) :
      ∃ e : (B x₀).ker ≃L[ℝ] (held (mark x)).ker,
        ∀ w, s x (hU hx) (e w : V (slow (mark x))) = A x w := by
    let c := s x (hU hx)
    letI : FiniteDimensional ℝ (V (slow (mark x))) :=
      FiniteDimensional.of_injective c.toLinearEquiv.toLinearMap c.injective
    let b := (held (mark x)).toContinuousLinearMap
    let t := CriticalEmbedding.Phase1.bundleRowKernelEquiv b (B x) c d (hBh x (hU hx))
    refine ⟨(φ x hx).trans t.symm, ?_⟩
    intro w
    change c (c.symm ((φ x hx w : (B x).ker) : S)) = A x w
    exact (c.apply_symm_apply _).trans (hφ x hx w)
  choose eW heW using hactual
  refine ⟨U, hUopen, hxU, hU, A, eW, hA, heW, fun i ↦ ((hρ i).mono hU).clm_comp hA, ?_⟩
  intro x hx i w
  rw [← heW x hx w, Phase1.restrictedRow_apply]
  exact hρh x (hU hx) i _

end CriticalEmbedding.Stress

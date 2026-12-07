import CriticalEmbedding.SignedPencils.P04.RegisteredVerticalPolarFrame

/-! # A local smooth frame of the reference normal at the material point

A single polar chart is used on the projection gap ball about the marked
fiber. The values away from that open chart extend the pointwise field
used by the C51 recipe. Regularity is asserted on the chosen chart.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Manifold Module Set GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped Classical InnerProductSpace ContDiff

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {M : Type*} {n p : ℕ} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

/-- The entire weak fiber has local smooth Euclidean coordinates. The
ambient representative on the chart transports precisely the marked
normal basis by the nearby-plane polar. -/
theorem exists_registered_local_weak_frame (f : M → Eu p)
    (hf : ContMDiff IM 𝓘(ℝ,Eu p) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu p) f x)) (x₀ : M) :
    let S := fun x => normalSpace (I:=IM) f x
    let U := {x | ‖(S x).starProjection - (S x₀).starProjection‖ < 1}
    IsOpen U ∧ x₀ ∈ U ∧
      ∃ frame : ∀ x, Eu (p-n) ≃ₗᵢ[ℝ] S x,
      ∃ A : M → Eu (p-n) →L[ℝ] Eu p,
        ContMDiffOn IM 𝓘(ℝ,Eu (p-n) →L[ℝ] Eu p) ∞ A U ∧
        ∀ x ∈ U, A x = (S x).subtypeL.comp (frame x).toContinuousLinearEquiv.toContinuousLinearMap := by
  intro S U
  have size (x) : finrank ℝ (S x) = p-n := by
    simpa only [finrank_euclideanSpace_fin] using immersion_normal_rank (I:=IM) f x (hi x)
  let b := fun x => (stdOrthonormalBasis ℝ (S x)).reindex (finCongr (size x))
  let E := (b x₀).repr.symm
  let B := (S x₀).subtypeL.comp E.toContinuousLinearEquiv.toContinuousLinearMap
  let frame : ∀ x, Eu (p-n) ≃ₗᵢ[ℝ] S x := fun x =>
    if h : ‖(S x).starProjection - (S x₀).starProjection‖ < 1 then
      E.trans (actualNormalPolarEquiv (S x) (S x₀) h)
    else (b x).repr.symm
  let P := fun x => (S x).starProjection
  let T := fun x => actualPolarOperator (P x) (P x₀)
  have smooth : ContMDiff IM 𝓘(ℝ,Eu p →L[ℝ] Eu p) ∞ P :=
    smooth_immersion_normal_projection (I:=IM) f hf hi
  have op : IsOpen U := isOpen_lt ((smooth.continuous.sub continuous_const).norm) continuous_const
  have at₀ : x₀ ∈ U := by simp [U]
  have polar : ContMDiffOn IM 𝓘(ℝ,Eu p →L[ℝ] Eu p) ∞ T U :=
    contMDiffOn_actualPolarOperator IM P (fun _ => P x₀) U smooth.contMDiffOn contMDiffOn_const
      (fun _ hx => hx)
  refine ⟨op,at₀,frame,fun x => (T x).comp B,polar.clm_comp contMDiffOn_const,?_⟩
  intro x hx
  have hx' : ‖(S x).starProjection - (S x₀).starProjection‖ < 1 := hx
  apply ContinuousLinearMap.ext
  intro v
  simp only [frame,dif_pos hx',ContinuousLinearMap.comp_apply]
  change actualPolarOperator (P x) (P x₀) (E v).val = (actualNormalPolarEquiv (S x) (S x₀) hx' (E v)).val
  change actualPolarOperator (S x).starProjection (S x₀).starProjection (E v).val = _
  rw [← actualNormalPolarEquiv_operator (S x) (S x₀) hx']
  simp [ContinuousLinearMap.comp_apply]

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_registered_local_weak_frame

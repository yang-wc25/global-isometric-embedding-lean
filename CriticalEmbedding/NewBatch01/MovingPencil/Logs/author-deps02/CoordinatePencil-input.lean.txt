import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading
import CriticalEmbedding.Foundations.Phase1.KernelReadings

/-!
# The material derivative of the pencil in one actual kernel chart

TeX 2527–2545 fixes a single kernel frame for every pencil argument and
differentiates its matrix in material coordinates. A change of the frame
inclusion changes the pencil linearly. For a right-null covector the
derivative on any frame vector reads the physical row derivative through
the canonical coefficient for the chosen metric. Both pencil arguments are
strong dual covectors.
-/

noncomputable section
open Filter GlobalEmbedding.Paper
open scoped ContDiff Topology

namespace CriticalEmbedding.Phase1

section Frame

variable {S V F : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Assign the pencil on a fixed frame space to its actual ambient inclusion.
The assignment itself is continuous linear in that inclusion. -/
def coordinatePencilOperator (j : S ≃ₗ[ℝ] SymmetricSquare V) (ξ : StrongDual ℝ V) :
    (F →L[ℝ] S) →L[ℝ] StrongDual ℝ V →L[ℝ] StrongDual ℝ F :=
  let L : StrongDual ℝ V →L[ℝ] StrongDual ℝ S :=
    ((ContinuousLinearMap.compL ℝ S V ℝ) ξ).comp (contractionKernelCovectorOperator j.toLinearMap)
  let P : (F →L[ℝ] S) →L[ℝ] StrongDual ℝ S →L[ℝ] StrongDual ℝ F :=
    (ContinuousLinearMap.compL ℝ F S ℝ).flip
  let A : (StrongDual ℝ S →L[ℝ] StrongDual ℝ F) →L[ℝ] StrongDual ℝ V →L[ℝ] StrongDual ℝ F :=
    ContinuousLinearMap.precomp (StrongDual ℝ F) L
  A.comp P

@[simp] theorem coordinatePencilOperator_apply (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (ξ : StrongDual ℝ V) (J : F →L[ℝ] S) (b : StrongDual ℝ V) (u : F) :
    coordinatePencilOperator j ξ J b u = mixedStressCovector j ξ b (J u) := rfl

/-- Differentiate the entire operator before evaluating on a covector and a
frame vector. No derivative of an external choice of frame extension occurs. -/
theorem fderiv_coordinatePencilOperator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (ξ : StrongDual ℝ V) (J : X → F →L[ℝ] S)
    {x : X} (hJ : DifferentiableAt ℝ J x) (k : X) (b : StrongDual ℝ V) (u : F) :
    (fderiv ℝ (fun y ↦ coordinatePencilOperator j ξ (J y)) x k) b u =
      mixedStressCovector j ξ b (fderiv ℝ J x k u) := by
  let A := coordinatePencilOperator (F := F) j ξ
  have hA : HasFDerivAt (⇑A) A (J x) := ContinuousLinearMap.hasFDerivAt
    (E := F →L[ℝ] S) (F := StrongDual ℝ V →L[ℝ] StrongDual ℝ F) (x := J x) A
  have h := HasFDerivAt.comp (g := A) (g' := A) (f := J) x hA hJ.hasFDerivAt
  change (fderiv ℝ (⇑A ∘ J) x k) b u = _
  rw [h.fderiv]
  rfl

end Frame

namespace KernelAtlasChart

variable {X S V W F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : X → S →L[ℝ] W} {i : X} (c : KernelAtlasChart B F i)

/-- On the chart domain this operator is exactly the actual pencil followed
by the chart reading. The same chart reads all right arguments. -/
theorem coordinatePencil_eq_reading (j : S ≃ₗ[ℝ] SymmetricSquare V) (ξ : StrongDual ℝ V)
    (x : X) (hx : x ∈ c.domain) :
    coordinatePencilOperator j ξ (c.inclusion x) =
      (c.reading x hx).comp (normedMixedStressPencil j (B x) ξ) := by
  ext b u
  change mixedStressCovector j ξ b (c.inclusion x u) =
    mixedStressCovector j ξ b (c.fiberEquiv x hx u : S)
  rw [c.inclusion_eq x hx u]

/-- Frame coordinates preserve precisely the intrinsic right kernel. -/
theorem coordinatePencil_ker (j : S ≃ₗ[ℝ] SymmetricSquare V) (ξ : StrongDual ℝ V)
    (x : X) (hx : x ∈ c.domain) :
    (coordinatePencilOperator j ξ (c.inclusion x)).ker = (normedMixedStressPencil j (B x) ξ).ker := by
  rw [c.coordinatePencil_eq_reading j ξ x hx]
  ext b
  constructor
  · intro hb
    change normedMixedStressPencil j (B x) ξ b = 0
    ext q
    obtain ⟨u, rfl⟩ := (c.fiberEquiv x hx).surjective q
    exact congrArg (fun l : StrongDual ℝ F ↦ l u)
      (show c.reading x hx (normedMixedStressPencil j (B x) ξ b) = 0 from hb)
  · intro hb
    change c.reading x hx (normedMixedStressPencil j (B x) ξ b) = 0
    rw [show normedMixedStressPencil j (B x) ξ b = 0 from hb, map_zero]

variable [FiniteDimensional ℝ W]

/-- The negative derivative of the actual frame pencil on a right-null
direction is the material row derivative read by the canonical metric
coefficient. Its value on the left is the derivative of the entire pencil. -/
theorem coordinatePencil_derivative_reading (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (ξ b : StrongDual ℝ V) (x : X) (hx : x ∈ c.domain)
    (hB : DifferentiableAt ℝ B x) (hs : Function.Surjective (B x))
    (H : S ≃L[ℝ] StrongDual ℝ S) (hH : ∀ q : S, q ≠ 0 → 0 < H q q)
    (hb : b ∈ (coordinatePencilOperator j ξ (c.inclusion x)).ker) (k : X) (u : F) :
    -((fderiv ℝ (fun y ↦ coordinatePencilOperator j ξ (c.inclusion y)) x k) b u) =
      metricRowCoefficient H (B x) (mixedStressCovector j ξ b)
        (fderiv ℝ B x k (c.inclusion x u)) := by
  have hJ : DifferentiableAt ℝ c.inclusion x :=
    ((c.smooth_inclusion.differentiableOn (by simp)) x hx).differentiableAt (c.isOpen_domain.mem_nhds hx)
  have hQ : DifferentiableAt ℝ (fun y ↦ c.inclusion y u) x :=
    hJ.clm_apply (differentiableAt_const u)
  have hzero : (fun y ↦ B y (c.inclusion y u)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [c.isOpen_domain.mem_nhds hx] with y hy
    rw [c.inclusion_eq y hy u]
    exact (c.fiberEquiv y hy u).property
  have hnull := (mem_normedMixedStressPencil_ker_iff j (B x) ξ b).mp
    ((c.coordinatePencil_ker j ξ x hx) ▸ hb)
  have h := metricRowCoefficient_kernel_section_reading B (fun y ↦ c.inclusion y u) hB hQ hzero
    H hH hs (mixedStressCovector j ξ b) hnull k
  have he := congrArg (fun L : X →L[ℝ] S ↦ L k) (fderiv_clm_apply hJ (differentiableAt_const u))
  change fderiv ℝ (fun y ↦ c.inclusion y u) x k =
    c.inclusion x (fderiv ℝ (fun _ : X ↦ u) x k) + fderiv ℝ c.inclusion x k u at he
  rw [fderiv_const_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add] at he
  rw [he] at h
  rw [fderiv_coordinatePencilOperator j ξ c.inclusion hJ]
  exact h

end KernelAtlasChart
end CriticalEmbedding.Phase1
